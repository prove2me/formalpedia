-- Prove2me | Theorems.hex_74.hex_c5.Thm_HunterPDE_Hyperbolic_abstract_energy_continuity
-- name    : HunterPDE.Hyperbolic.abstract_energy_continuity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T11:33:50.541268+00:00
-- url     : https://prove2.me/theorems/74c55b8e-8896-410c-b37f-312c829a8231
-- title:
--   Energy identity and $C([0,T];\mathcal V)\times C([0,T];\mathcal H)$ continuity for weak solutions of abstract second-order hyperbolic equations
-- statement:
--   Let $\mathcal V,\mathcal H$ be separable real Hilbert spaces and $\iota:\mathcal V\to\mathcal H$ a continuous injective linear map with dense range; $h\in\mathcal H$ acts on $\mathcal V$ by $v\mapsto(h,\iota v)_{\mathcal H}$. Let $T>0$ and let $A(t),A'(t)$ be continuous bilinear forms on $\mathcal V$ such that, for $t\in[0,T]$ and $x,y\in\mathcal V$,
--   $$|A(t)(x,y)|\le M\|x\|\|y\|,\quad |A'(t)(x,y)|\le M\|x\|\|y\|,\quad A(t)(x,y)=A(t)(y,x),\quad \theta\|x\|^2\le A(t)(x,x)+\lambda\|\iota x\|^2$$
--   with $\theta>0$, $t\mapsto A'(t)(x,y)$ is measurable and $A(t)(x,y)-A(s)(x,y)=\int_s^tA'(r)(x,y)\,dr$ for $s,t\in[0,T]$.
--
--   Suppose $u\in L^2(0,T;\mathcal V)$, $u_t\in L^2(0,T;\mathcal H)$, $u_{tt}\in L^2(0,T;\mathcal V')$ and $F\in L^2(0,T;\mathcal H)$, where $u_t$ is the weak time derivative of $\iota u$ and $u_{tt}$ the weak time derivative of $u_t$ in $\mathcal V'$, and
--   $$\langle u_{tt}(t),v\rangle+A(t)(u(t),v)=(F(t),\iota v)_{\mathcal H}\quad\text{for a.e. }t\in(0,T)\text{ and all }v\in\mathcal V.$$
--   Then there are $\bar u\in C([0,T];\mathcal V)$ and $\bar v\in C([0,T];\mathcal H)$ with $\bar u=u$ and $\bar v=u_t$ a.e. on $(0,T)$, the function $2(F,u_t)_{\mathcal H}+A'(t)(u,u)$ is integrable on $(0,T)$, and for every $t\in[0,T]$
--   $$\|\bar v(t)\|^2+A(t)(\bar u(t),\bar u(t))=\|\bar v(0)\|^2+A(0)(\bar u(0),\bar u(0))+\int_0^t\big(2(F,u_t)_{\mathcal H}+A'(s)(u,u)\big)\,ds.$$
--
--   This combines the energy identity (7.19) of Lemma 7.10 with the continuity statement of Proposition 7.11: weak solutions are continuous with values in the energy space, and the energy is the absolutely continuous function prescribed by (7.19).
-- source:
--   J. K. Hunter, Notes on Partial Differential Equations (UC Davis, revised 6/18/2014), Chapter 7, https://www.math.ucdavis.edu/~hunter/pdes/pde_notes.pdf; Lemma 7.10 (p. 218) and Proposition 7.11 (p. 219), stated for an abstract Hilbert triple; cf. J.-L. Lions and E. Magenes, Non-Homogeneous Boundary Value Problems and Applications I, Chapter 3, Section 8.4.

import Mathlib
import Definitions.hex_28.hex_ae.Def_HunterPDE_Hyperbolic_WeakTimeDeriv

namespace HunterPDE.Hyperbolic

open MeasureTheory Set

theorem abstract_energy_continuity {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] [TopologicalSpace.SeparableSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (ι : V →L[ℝ] H) (hι : Function.Injective ι) (hdense : DenseRange ι)
    (T : ℝ) (hT : 0 < T) (A A' : ℝ → V →L[ℝ] V →L[ℝ] ℝ) (M θ lam : ℝ) (hθ : 0 < θ)
    (hAM : ∀ t ∈ Icc 0 T, ∀ x y, |A t x y| ≤ M * ‖x‖ * ‖y‖)
    (hA'M : ∀ t ∈ Icc 0 T, ∀ x y, |A' t x y| ≤ M * ‖x‖ * ‖y‖)
    (hsymm : ∀ t ∈ Icc 0 T, ∀ x y, A t x y = A t y x)
    (hcoer : ∀ t ∈ Icc 0 T, ∀ x, θ * ‖x‖ ^ 2 ≤ A t x x + lam * ‖ι x‖ ^ 2)
    (hmeas : ∀ x y, Measurable (fun t => A' t x y))
    (hftc : ∀ x y, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, A t x y - A s x y = ∫ r in s..t, A' r x y)
    (u : ℝ → V) (u_t : ℝ → H) (u_tt : ℝ → StrongDual ℝ V) (F : ℝ → H)
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T)))
    (hut : MemLp u_t 2 (volume.restrict (Ioo 0 T)))
    (hutt : MemLp u_tt 2 (volume.restrict (Ioo 0 T)))
    (hF : MemLp F 2 (volume.restrict (Ioo 0 T)))
    (hd1 : HasWeakTimeDeriv T (fun t => ι (u t)) u_t)
    (hd2 : HasWeakTimeDeriv T (fun t => (innerSL ℝ (u_t t)).comp ι) u_tt)
    (heq : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ v : V,
      u_tt t v + A t (u t) v = inner ℝ (F t) (ι v)) :
    ∃ (ub : ℝ → V) (vb : ℝ → H), ContinuousOn ub (Icc 0 T) ∧ ContinuousOn vb (Icc 0 T) ∧
      ub =ᵐ[volume.restrict (Ioo 0 T)] u ∧ vb =ᵐ[volume.restrict (Ioo 0 T)] u_t ∧
      IntegrableOn (fun t => 2 * inner ℝ (F t) (u_t t) + A' t (u t) (u t)) (Ioo 0 T) ∧
      ∀ t ∈ Icc 0 T, ‖vb t‖ ^ 2 + A t (ub t) (ub t) =
        ‖vb 0‖ ^ 2 + A 0 (ub 0) (ub 0) +
          ∫ s in (0 : ℝ)..t, (2 * inner ℝ (F s) (u_t s) + A' s (u s) (u s)) := by sorry

end HunterPDE.Hyperbolic
