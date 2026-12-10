-- Prove2me | Theorems.hex_58.hex_db.Thm_GlobalTheory_T_exists_nontrivial_character_finite_comm_group
-- name    : GlobalTheory.T.exists_nontrivial_character_finite_comm_group
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T09:28:44.758388+00:00
-- url     : https://prove2.me/theorems/58db2cdf-2159-589d-bbab-a56b9ea84ff4
-- title:
--   T: exists nontrivial character finite comm group
-- statement:
--   The T construction uses the exists nontrivial character finite comm group property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNontrivialCharacterFiniteCommGroupStatement.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNontrivialCharacterFiniteCommGroupStatement.lean#L13-L14

import Mathlib
import Definitions.hex_a6.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNontrivialCharacterFiniteCommGroup
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_29.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_RelativeAmpleness_RelAmpleAndKTrivIff
import Definitions.hex_24.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCharacter
import Definitions.hex_66.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNontrivialCharacterFiniteCommGroupStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.CharKer
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_nontrivial_character_finite_comm_group : ∀ (K : Type) [Field K] (N : Over (Sp K)) [GrpObj N] [IsCommMonObj N], IsFinite N.hom → (𝟙 N ≠ (1 : N ⟶ N)) → ∃ (T : Over (Sp K)) (χ : Γ((N ⊗ T).left, ⊤)ˣ), IsCharacter χ ∧ χ ≠ 1 := by sorry
