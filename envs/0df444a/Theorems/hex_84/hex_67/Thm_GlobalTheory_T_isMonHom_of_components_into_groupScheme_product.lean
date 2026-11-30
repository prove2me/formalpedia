-- Prove2me | Theorems.hex_84.hex_67.Thm_GlobalTheory_T_isMonHom_of_components_into_groupScheme_product
-- name    : GlobalTheory.T.isMonHom_of_components_into_groupScheme_product
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:54:49.365341+00:00
-- url     : https://prove2.me/theorems/84676164-50b4-591a-84bb-649ab1ef7adc
-- title:
--   T: is Mon Hom of components into group Scheme product
-- statement:
--   The T construction uses the is Mon Hom of components into group Scheme product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsMonHomOfComponentsIntoGroupSchemeProductStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsMonHomOfComponentsIntoGroupSchemeProductStatement.lean#L10-L11

import Mathlib
import Definitions.hex_c4.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMonHomOfComponentsIntoGroupSchemeProduct
import Mathlib
import Definitions.hex_6e.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMonHomProdPow
import Definitions.hex_ce.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMonHomOfComponentsIntoGroupSchemeProductStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc GlobalTheory.ActFin
open scoped CategoryTheory.Obj
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isMonHom_of_components_into_groupScheme_product : ∀ (T : Scheme.{0}) (A' B' C : Over T) [GrpObj A'] [GrpObj B'] [GrpObj C] (r : ℕ) (pr' : Fin r → (B' ⟶ A')), (∀ u, IsMonHom (pr' u)) → (∀ (X : Over T) (y : Fin r → (X ⟶ A')), ∃! x : X ⟶ B', ∀ u, x ≫ pr' u = y u) → ∀ Φ : C ⟶ B', (∀ u, IsMonHom (Φ ≫ pr' u)) → IsMonHom Φ := by sorry
