-- Prove2me | Theorems.hex_8c.hex_ed.Thm_WeilConjectures_Etale_relStep_exists_neighbourhood_constant_h0
-- name    : WeilConjectures.Etale.relStep_exists_neighbourhood_constant_h0
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T20:09:44.1318+00:00
-- url     : https://prove2.me/theorems/8ced4661-66e0-5c40-9a17-bce6ea7c3332
-- title:
--   A neighbourhood on which $H^0$ of geometric fibres becomes constant
-- statement:
--   An elementary fibration datum $D$ over a ring $B$ consists of a scheme $X$, a morphism $f:X\to\operatorname{Spec}B$ and a finite morphism $\pi:X\to\mathbb P^1_B$ over $\operatorname{Spec}B$. For a ring map $\varphi:B\to B'$, an open immersion $e:W\to X$ and an étale $j_0:W_0\to W$, write $X_{B'}$, $W_{B'}$, $W_{0,B'}$ for the base changes along $\operatorname{Spec}B'\to\operatorname{Spec}B$, and $R^qf'_!$ for $R^q$ of the proper projection $X_{B'}\to\operatorname{Spec}B'$ composed with extension by zero along $W_{B'}\to X_{B'}$. For a geometric point $s:\operatorname{Spec}\Omega\to\operatorname{Spec}B$ ($\Omega$ separably closed), $\mathcal O^{sh}$ is the strict henselization of $B$ at $s$. $H^i(X,\Lambda)$ denotes étale cohomology with coefficients $\Lambda=\mathbb Z/\ell^{\nu+1}$.
--
--   Let $K$ be perfect, $B$ a finitely generated $K$-algebra with $\ell$ invertible, $W$ affine with an étale $u:W\to\mathbb A^1_B$ and $f\circ e=\mathrm{pr}\circ u$, $j_0:W_0\to W$ étale with $W_0$ affine, $w_0\in W_0$ closed over $s$, $x\in\operatorname{Spec}\mathcal O^{sh}$, $t$ the geometric point $\operatorname{Spec}\overline{\kappa(x)}$ and $\pi:W_{0,\mathcal O^{sh}}\to\operatorname{Spec}\mathcal O^{sh}$. There are an étale $j:U\to W_{0,\mathcal O^{sh}}$ and $y\in U$ over $w_0$ such that every element of $H^0$ of the geometric fibre of $\pi$ at $t$ pulls back to the fibre of $\pi\circ j$ at $t$ as the pullback of an element of $H^0(\operatorname{Spec}\overline{\kappa(x)},\Lambda)$.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, reformulation of local acyclicity without henselizations: the image of $H^0$ of geometric fibres, its dual in $H^2_c$, and the trace, pp. 147–148 (PDF pp. 163–164). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6d.hex_25.Def_WeilConjectures_PoincareDuality_AcycLocal
import Definitions.hex_d9.hex_35.Def_WeilConjectures_PoincareDuality_FundSuccCore

open WeilConjectures WeilConjectures.P1Proper
open WeilConjectures.Etale
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.ShStalk
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.AcycLocal WeilConjectures.PoincareDuality.FundSucc
open WeilConjectures.P1Proper.ElemFib

theorem WeilConjectures.Etale.relStep_exists_neighbourhood_constant_h0
    (ℓ : ℕ) [Fact ℓ.Prime] (K : Type) [Field K] [PerfectField K] {B : Type} [CommRing B]
    [Algebra K B] [Algebra.FiniteType K B] (hℓ : IsUnit (ℓ : B))
    (D : ElemFibData B) {W : Scheme.{0}} (e : W ⟶ D.X) [IsOpenImmersion e] [IsAffine W]
    (u : W ⟶ Spec (.of (Polynomial B)))
    [Etale u] (hu : e ≫ D.f = u ≫ piA1 B) {W₀ : Scheme.{0}} (j₀ : W₀ ⟶ W)
    [Etale j₀] [IsAffine W₀] (w₀ : W₀) (hw₀ : IsClosed ({w₀} : Set W₀))
    {Ω₀ : Type} [Field Ω₀] [IsSepClosed Ω₀] (s : Spec (.of Ω₀) ⟶ Spec (.of B))
    (hws : (j₀ ≫ e ≫ D.f) w₀ = s default)
    (ν : ℕ) (x : Spec (OSh s)) :
    let φ := algebraMap B (OSh s)
    let π := bcPi D e j₀ φ
    let t := algPt (Spec (OSh s)) x
    ∃ (U : Scheme.{0}) (j : U ⟶ bcW₀ D e j₀ φ) (_ : Etale j) (y : U),
      pullback.fst j₀ _ (j y) = w₀ ∧
      ∀ z : (const (fib t π) (Lam.{0} ℓ ν)).H 0,
        ∃ d : (const _ (Lam.{0} ℓ ν)).H 0,
          pullbackH (fibMap t π j) (Lam.{0} ℓ ν) 0 z =
            pullbackH (pullback.snd (j ≫ π) t) (Lam.{0} ℓ ν) 0 d := by sorry
