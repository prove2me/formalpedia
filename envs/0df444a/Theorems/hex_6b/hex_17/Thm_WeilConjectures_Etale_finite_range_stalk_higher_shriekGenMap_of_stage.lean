-- Prove2me | Theorems.hex_6b.hex_17.Thm_WeilConjectures_Etale_finite_range_stalk_higher_shriekGenMap_of_stage
-- name    : WeilConjectures.Etale.finite_range_stalk_higher_shriekGenMap_of_stage
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T15:52:11.260937+00:00
-- url     : https://prove2.me/theorems/6b17e292-ddbe-5c15-8488-faa983cb39f9
-- title:
--   Bounds on stalk images of generator maps pass to base changes
-- statement:
--   For open immersions $j:U\to P$, $j':U'\to P'$, morphisms $p:P\to Y$, $p':P'\to Y'$ and cartesian squares $U'=U\times_PP'$, $P'=P\times_YY'$ (along $v:Y'\to Y$), the base change map $v^*R^qp_*j_!\to R^qp'_*j'_!(\cdot)|_{U'}$ is `higherShriekBaseChange`. For an étale $j:V\to U$ and a prime $\ell$, $\Lambda_j=j_!j^*\Lambda$ with $\Lambda=\mathbb Z/\ell^{\nu+1}$; for $g$ étale over $V$, $\Lambda_{j\circ g}\to\Lambda_j$ is the induced map (the counit of $g_!\dashv g^*$). Assume the base change map in degree $q$ is an isomorphism. Let $a:W_0\to U$, $h:V\to W_0$ be étale with base changes $a'$, $h'$ (cartesian squares), $t$ a geometric point of $Y'$ and $n\in\mathbb N$. If the stalk at $v\circ t$ of $R^qp_*j_!(\Lambda_{a\circ h}\to\Lambda_a)$ has finite image with at most $n$ elements, so does the stalk at $t$ of $R^qp'_*j'_!(\Lambda_{a'\circ h'}\to\Lambda_{a'})$.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, Theorem 8.7 (1), p. 91 (PDF p. 107). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ac.hex_d3.Def_WeilConjectures_Etale_HigherShriekBaseChange
import Definitions.hex_d2.hex_09.Def_WeilConjectures_PoincareDuality_RelDualityGen

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality

theorem WeilConjectures.Etale.finite_range_stalk_higher_shriekGenMap_of_stage (ℓ : ℕ) [Fact ℓ.Prime]
    {U P Y U' P' Y' : Scheme.{0}}
    (j : U ⟶ P) (p : P ⟶ Y) (j' : U' ⟶ P') (p' : P' ⟶ Y') [IsOpenImmersion j]
    [IsOpenImmersion j'] {i : P' ⟶ P} {u : U' ⟶ U} {v : Y' ⟶ Y}
    (hJ : IsPullback u j' j i) (hP : IsPullback i p' p v) (q : ℕ)
    [IsIso (higherShriekBaseChange j p j' p' hJ hP q)] {W₀ W₀' V V' : Scheme.{0}}
    (a : W₀ ⟶ U) [AlgebraicGeometry.Etale a] (a' : W₀' ⟶ U')
    [AlgebraicGeometry.Etale a'] (h : V ⟶ W₀) [AlgebraicGeometry.Etale h]
    (h' : V' ⟶ W₀') [AlgebraicGeometry.Etale h'] {w : W₀' ⟶ W₀} {x : V' ⟶ V}
    (hA : IsPullback w a' a u) (hH : IsPullback x h' h w) (ν : ℕ)
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (t : Spec (.of Ω) ⟶ Y') (n : ℕ) :
    let m := (Scheme.pointSmallEtale (t ≫ v)).sheafFiber.map
      ((RfShriek.higher j p q).map (shriekGenMap ℓ a h ν))
    let m' := (Scheme.pointSmallEtale t).sheafFiber.map
      ((RfShriek.higher j' p' q).map (shriekGenMap ℓ a' h' ν))
    Finite (Set.range m) ∧ Nat.card (Set.range m) ≤ n →
      Finite (Set.range m') ∧ Nat.card (Set.range m') ≤ n := by sorry
