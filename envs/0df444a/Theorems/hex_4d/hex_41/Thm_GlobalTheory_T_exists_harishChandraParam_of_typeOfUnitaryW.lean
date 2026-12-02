-- Prove2me | Theorems.hex_4d.hex_41.Thm_GlobalTheory_T_exists_harishChandraParam_of_typeOfUnitaryW
-- name    : GlobalTheory.T.exists_harishChandraParam_of_typeOfUnitaryW
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T09:44:23.475481+00:00
-- url     : https://prove2.me/theorems/4d41e9f9-7d91-5a1d-b7dd-d328dbc1701b
-- title:
--   T: exists harish Chandra Param of type Of Unitary W
-- statement:
--   The T construction uses the exists harish Chandra Param of type Of Unitary W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsHarishChandraParamOfTypeOfUnitaryWStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsHarishChandraParamOfTypeOfUnitaryWStatement.lean#L8-L9

import Mathlib
import Definitions.hex_84.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsHarishChandraParamOfTypeOfUnitaryW
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_db.hex_63.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsHarishChandraParamOfTypeOfUnitaryWStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_harishChandraParam_of_typeOfUnitaryW : ∀ (k r : ℕ) (Wp : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp] (z : Fin (2 * r + k + 1) → ℂ) (π : Mx k r → (Wp →L[ℂ] Wp)) (u : ℕ → ℝ), Formalism.QuantumDeterminants.inWb k r z → 0 < Formalism.QuantumDeterminants.Tz k r z → Q.IsType k r z π u → ∃ u₀, PI.UpqRep.IsHCTypeW k r z u₀ π := by sorry
