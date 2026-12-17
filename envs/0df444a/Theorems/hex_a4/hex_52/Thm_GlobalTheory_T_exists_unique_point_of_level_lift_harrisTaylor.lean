-- Prove2me | Theorems.hex_a4.hex_52.Thm_GlobalTheory_T_exists_unique_point_of_level_lift_harrisTaylor
-- name    : GlobalTheory.T.exists_unique_point_of_level_lift_harrisTaylor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:46:25.762487+00:00
-- url     : https://prove2.me/theorems/a452b344-203d-5bb0-9870-81f4ad13c72e
-- title:
--   T: exists unique point of level lift harris Taylor
-- statement:
--   The T construction uses the exists unique point of level lift harris Taylor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniquePointOfLevelLiftHarrisTaylorStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniquePointOfLevelLiftHarrisTaylorStatement.lean#L7-L8

import Mathlib
import Definitions.hex_46.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniquePointOfLevelLiftHarrisTaylor
import Definitions.hex_b7.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelPosOfCoprime
import Definitions.hex_20.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniquePointOfLevelLiftHarrisTaylorStatement
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_unique_point_of_level_lift_harrisTaylor : ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (R : Type) [CommRing R] (b : Base D R) (N N' : ℕ), 3 ≤ N → ∀ (hd : N ∣ N') (hc : N'.Coprime p) (M : Model b N) (M' : Model b N') (π : M'.X ⟶ M.X), π ≫ M.s = M'.s → ∀ (om : ObjMap (M'.univ.forget N hd hc) M.univ π) (T : Over M.X) (lv : D.La → (T ⟶ M.univ.A)), IsLift M.univ N' T lv → ∃ g : T.left ⟶ M'.X, g ≫ π = T.hom ∧ ∀ a, (lv a).left = g ≫ (M'.univ.eta a).left ≫ om.φ := by sorry
