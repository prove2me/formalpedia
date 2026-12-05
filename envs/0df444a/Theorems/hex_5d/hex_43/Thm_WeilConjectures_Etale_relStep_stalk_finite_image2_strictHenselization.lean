-- Prove2me | Theorems.hex_5d.hex_43.Thm_WeilConjectures_Etale_relStep_stalk_finite_image2_strictHenselization
-- name    : WeilConjectures.Etale.relStep_stalk_finite_image2_strictHenselization
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T22:04:44.274832+00:00
-- url     : https://prove2.me/theorems/5d437149-ccc6-57db-ad2a-168c2ea8e1a5
-- title:
--   Bound on degree-two stalk images over the strict henselization, stable under refinement
-- statement:
--   An elementary fibration datum $D$ over a ring $B$ consists of a scheme $X$, a morphism $f:X\to\operatorname{Spec}B$ and a finite morphism $\pi:X\to\mathbb P^1_B$ over $\operatorname{Spec}B$. For a ring map $\varphi:B\to B'$, an open immersion $e:W\to X$ and an étale $j_0:W_0\to W$, write $X_{B'}$, $W_{B'}$, $W_{0,B'}$ for the base changes along $\operatorname{Spec}B'\to\operatorname{Spec}B$, and $R^qf'_!$ for $R^q$ of the proper projection $X_{B'}\to\operatorname{Spec}B'$ composed with extension by zero along $W_{B'}\to X_{B'}$. For an étale $j:V\to U$ and a prime $\ell$, $\Lambda_j=j_!j^*\Lambda$ with $\Lambda=\mathbb Z/\ell^{\nu+1}$; for $g$ étale over $V$, $\Lambda_{j\circ g}\to\Lambda_j$ is the induced map (the counit of $g_!\dashv g^*$). For a geometric point $s:\operatorname{Spec}\Omega\to\operatorname{Spec}B$ ($\Omega$ separably closed), $\mathcal O^{sh}$ is the strict henselization of $B$ at $s$.
--
--   Let $K$ be perfect, $B$ a finitely generated $K$-algebra with $\ell$ invertible, $W$ affine with an étale $u:W\to\mathbb A^1_B$ and $f\circ e=\mathrm{pr}\circ u$, $j_0:W_0\to W$ étale with $W_0$ affine, $w_0\in W_0$ closed over $s$, $x\in\operatorname{Spec}\mathcal O^{sh}$ and $J:W_{0,\mathcal O^{sh}}\to W_{\mathcal O^{sh}}$. There are an affine $U$ with an étale $j:U\to W_{0,\mathcal O^{sh}}$ and a point over $w_0$ such that the stalk at $\operatorname{Spec}\overline{\kappa(x)}$ of $R^2f'_!(\Lambda_{J\circ j}\to\Lambda_J)$ has finite image with at most $\ell^{\nu+1}$ elements, and the same holds with $j$ replaced by $j\circ k$ for every étale $k:Z\to U$.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, reformulation of local acyclicity without henselizations: the image of $H^0$ of geometric fibres, its dual in $H^2_c$, and the trace, pp. 147–148 (PDF pp. 163–164). M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Théorie des topos et cohomologie étale des schémas, tome 3, re-edition (Exposés IX–XIX), Exposé XVIII, 1.6.9 (passage to the limit and reduction to a strictly local base), PDF p. 361. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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

theorem WeilConjectures.Etale.relStep_stalk_finite_image2_strictHenselization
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
    ∃ (U : Scheme.{0}) (j : U ⟶ bcW₀ D e j₀ φ) (_ : Etale j) (y : U),
      IsAffine U ∧ pullback.fst j₀ _ (j y) = w₀ ∧
      let m := (Scheme.pointSmallEtale (algPt _ x)).sheafFiber.map
        ((bcHigher D e φ 2).map (shriekGenMap ℓ (bcJ₀ D e j₀ φ) j ν))
      (Finite (Set.range m) ∧ Nat.card (Set.range m) ≤ ℓ ^ (ν + 1)) ∧
      ∀ {Z : Scheme.{0}} (k : Z ⟶ U) [Etale k],
        let m' := (Scheme.pointSmallEtale (algPt _ x)).sheafFiber.map
          ((bcHigher D e φ 2).map (shriekGenMap ℓ (bcJ₀ D e j₀ φ) (k ≫ j) ν))
        Finite (Set.range m') ∧ Nat.card (Set.range m') ≤ ℓ ^ (ν + 1) := by sorry
