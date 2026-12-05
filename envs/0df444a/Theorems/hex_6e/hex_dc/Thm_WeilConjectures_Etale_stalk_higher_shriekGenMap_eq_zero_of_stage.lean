-- Prove2me | Theorems.hex_6e.hex_dc.Thm_WeilConjectures_Etale_stalk_higher_shriekGenMap_eq_zero_of_stage
-- name    : WeilConjectures.Etale.stalk_higher_shriekGenMap_eq_zero_of_stage
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T15:53:03.567821+00:00
-- url     : https://prove2.me/theorems/6edc9ffb-a687-5e48-a33d-924837001efc
-- title:
--   Vanishing of stalks of generator maps is preserved by base change
-- statement:
--   Consider cartesian squares $U'=U\times_PP'$ (open immersions $j$, $j'$) and $P'=P\times_YY'$ (morphisms $p$, $p'$, $v:Y'\to Y$), and assume the base change map $v^*R^qp_*j_!\to R^qp'_*j'_!v'^*$ is an isomorphism. Let $a:W_0\to U$, $h:V\to W_0$ be étale, with base changes $a':W_0'\to U'$ and $h':V'\to W_0'$ (cartesian squares). For a geometric point $t:\operatorname{Spec}\Omega\to Y'$: if the stalk at $v\circ t$ of $R^qp_*j_!(\Lambda_{a\circ h}\to\Lambda_a)$ is zero, then the stalk at $t$ of $R^qp'_*j'_!(\Lambda_{a'\circ h'}\to\Lambda_{a'})$ is zero ($\Lambda=\mathbb Z/\ell^{\nu+1}$).
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, Theorem 8.7 (1), p. 91 (PDF p. 107). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ac.hex_d3.Def_WeilConjectures_Etale_HigherShriekBaseChange
import Definitions.hex_d2.hex_09.Def_WeilConjectures_PoincareDuality_RelDualityGen

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality

theorem WeilConjectures.Etale.stalk_higher_shriekGenMap_eq_zero_of_stage (ℓ : ℕ) [Fact ℓ.Prime]
    {U P Y U' P' Y' : Scheme.{0}}
    (j : U ⟶ P) (p : P ⟶ Y) (j' : U' ⟶ P') (p' : P' ⟶ Y') [IsOpenImmersion j]
    [IsOpenImmersion j'] {i : P' ⟶ P} {u : U' ⟶ U} {v : Y' ⟶ Y}
    (hJ : IsPullback u j' j i) (hP : IsPullback i p' p v) (q : ℕ)
    [IsIso (higherShriekBaseChange j p j' p' hJ hP q)] {W₀ W₀' V V' : Scheme.{0}} (a : W₀ ⟶ U)
    [AlgebraicGeometry.Etale a] (a' : W₀' ⟶ U')
    [AlgebraicGeometry.Etale a'] (h : V ⟶ W₀) [AlgebraicGeometry.Etale h] (h' : V' ⟶ W₀')
    [AlgebraicGeometry.Etale h'] {w : W₀' ⟶ W₀} {x : V' ⟶ V}
    (hA : IsPullback w a' a u) (hH : IsPullback x h' h w) (ν : ℕ)
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (t : Spec (.of Ω) ⟶ Y')
    (H : (Scheme.pointSmallEtale (t ≫ v)).sheafFiber.map
      ((RfShriek.higher j p q).map (shriekGenMap ℓ a h ν)) = 0) :
    (Scheme.pointSmallEtale t).sheafFiber.map
      ((RfShriek.higher j' p' q).map (shriekGenMap ℓ a' h' ν)) = 0 := by sorry
