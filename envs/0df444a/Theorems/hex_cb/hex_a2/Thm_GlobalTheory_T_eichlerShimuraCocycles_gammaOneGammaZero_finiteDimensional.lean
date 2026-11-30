-- Prove2me | Theorems.hex_cb.hex_a2.Thm_GlobalTheory_T_eichlerShimuraCocycles_gammaOneGammaZero_finiteDimensional
-- name    : GlobalTheory.T.eichlerShimuraCocycles_gammaOneGammaZero_finiteDimensional
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:14:14.806753+00:00
-- url     : https://prove2.me/theorems/cba227b7-1d34-561d-a7e3-c584e6f50b07
-- title:
--   T: eichler Shimura Cocycles gamma One Gamma Zero finite Dimensional
-- statement:
--   The T construction uses the eichler Shimura Cocycles gamma One Gamma Zero finite Dimensional property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EichlerShimuraCocyclesGammaOneGammaZeroFiniteDimStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EichlerShimuraCocyclesGammaOneGammaZeroFiniteDimStatement.lean#L10-L11

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerShimuraCocyclesGammaOneGammaZeroFiniteDim
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_9e.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LiftApplyOfMemAdmissibleSubalgebra
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_be.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerShimuraCocyclesGammaOneGammaZeroFiniteDimStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.KZ.H3 Matrix
open scoped MatrixGroups
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.eichlerShimuraCocycles_gammaOneGammaZero_finiteDimensional : ∀ (N l w : ℕ), 0 < N → 0 < l → FiniteDimensional ℂ (GlobalTheory.HeckeFamilyMatrices.Z1 (GlobalTheory.HeckeFamilyMatrices.Lev N l) w) := by sorry
