-- Prove2me | Theorems.hex_6e.hex_e3.Thm_WeilConjectures_Etale_exists_disjoint_cover_of_isIntegralHom
-- name    : WeilConjectures.Etale.exists_disjoint_cover_of_isIntegralHom
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T04:45:30.883572+00:00
-- url     : https://prove2.me/theorems/6ee373a7-9d1f-5e3c-a0f8-61538aca63ac
-- title:
--   Covering sieves of an integral base change are refined by disjoint open covers
-- statement:
--   Let $f:Y\to X$ be integral (universe $u$), $U$ an étale $X$-scheme with a point $u$, and $R$ a covering sieve of $U\times_XY$. There are an étale $V\to U$ with a point over $u$ and finitely many étale $Y$-schemes $P_i$ with open immersions $P_i\to V\times_XY$ with pairwise disjoint images covering $V\times_XY$, whose composites to $U\times_XY$ lie in $R$.
--
--   **Formalization Note.** The statement file carries a local limit `set_option maxHeartbeats 1600000`.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct FiniteFields.Etale
universe u
set_option backward.isDefEq.respectTransparency.types false
variable {X Y : Scheme.{u}} (f : Y ⟶ X) [IsIntegralHom f]
set_option maxHeartbeats 1600000

theorem WeilConjectures.Etale.exists_disjoint_cover_of_isIntegralHom (U : X.Etale) (u : U.left)
    (R : Sieve ((smallEtaleBaseChange f).obj U))
    (hR : R ∈ smallEtaleSiteTopology Y ((smallEtaleBaseChange f).obj U)) :
    ∃ (V : X.Etale) (g : V ⟶ U) (v : V.left) (_ : g.left v = u) (n : ℕ) (P : Fin n → Y.Etale)
      (e : ∀ i, P i ⟶ (smallEtaleBaseChange f).obj V),
      (∀ i, R.arrows (e i ≫ (smallEtaleBaseChange f).map g)) ∧
      (∀ i, IsOpenImmersion (e i).left) ∧
      (⋃ i, Set.range (e i).left = Set.univ) ∧
      (∀ i j, i ≠ j → Disjoint (Set.range (e i).left) (Set.range (e j).left)) := by sorry
