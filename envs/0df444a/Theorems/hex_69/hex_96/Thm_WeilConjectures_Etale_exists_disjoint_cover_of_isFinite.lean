-- Prove2me | Theorems.hex_69.hex_96.Thm_WeilConjectures_Etale_exists_disjoint_cover_of_isFinite
-- name    : WeilConjectures.Etale.exists_disjoint_cover_of_isFinite
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T18:34:18.217813+00:00
-- url     : https://prove2.me/theorems/6996d732-3912-5565-bf8a-a02ab42fd91c
-- title:
--   Pushforward along a finite morphism: refining covers into disjoint pieces
-- statement:
--   Let $f:Y\to X$ be finite, $U$ étale over $X$, $u\in U$, and $R$ a covering sieve of $U\times_XY$. There is an étale neighbourhood $V\to U$ of $u$ and finitely many étale $P_i\to V\times_XY$ in $R$, with pairwise disjoint images covering the fibre over the point above $u$.
-- source:
--   SGA 4, Exp. VIII, 5.5 (proof); not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct FiniteFields.Etale
universe u
set_option backward.isDefEq.respectTransparency.types false
variable {X Y : Scheme.{u}} (f : Y ⟶ X) [IsFinite f]
set_option maxHeartbeats 1600000

theorem WeilConjectures.Etale.exists_disjoint_cover_of_isFinite (U : X.Etale) (u : U.left)
    (R : Sieve ((smallEtaleBaseChange f).obj U))
    (hR : R ∈ smallEtaleSiteTopology Y ((smallEtaleBaseChange f).obj U)) :
    ∃ (V : X.Etale) (g : V ⟶ U) (v : V.left) (_ : g.left v = u) (n : ℕ) (P : Fin n → Y.Etale)
      (e : ∀ i, P i ⟶ (smallEtaleBaseChange f).obj V),
      (∀ i, R.arrows (e i ≫ (smallEtaleBaseChange f).map g)) ∧
      (∀ i, IsOpenImmersion (e i).left) ∧
      (⋃ i, Set.range (e i).left = Set.univ) ∧
      (∀ i j, i ≠ j → Disjoint (Set.range (e i).left) (Set.range (e j).left)) := by sorry
