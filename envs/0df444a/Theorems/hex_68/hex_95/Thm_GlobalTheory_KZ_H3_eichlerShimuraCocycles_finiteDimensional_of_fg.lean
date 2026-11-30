-- Prove2me | Theorems.hex_68.hex_95.Thm_GlobalTheory_KZ_H3_eichlerShimuraCocycles_finiteDimensional_of_fg
-- name    : GlobalTheory.KZ.H3.eichlerShimuraCocycles_finiteDimensional_of_fg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:58:27.049746+00:00
-- url     : https://prove2.me/theorems/6895a417-cf36-5b61-963b-8b1b450f91c9
-- title:
--   H3: eichler Shimura Cocycles finite Dimensional of fg
-- statement:
--   The H3 construction uses the eichler Shimura Cocycles finite Dimensional of fg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EichlerShimuraCocyclesGammaOneGammaZeroFiniteDim.lean#L55-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EichlerShimuraCocyclesGammaOneGammaZeroFiniteDim.lean#L55-L70

import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_9e.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LiftApplyOfMemAdmissibleSubalgebra
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerShimuraCocyclesGammaOneGammaZeroFiniteDim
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
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.H3

theorem GlobalTheory.KZ.H3.eichlerShimuraCocycles_finiteDimensional_of_fg (Γ : Subgroup SL(2, ℤ)) [Group.FG Γ] (w : ℕ) :
    FiniteDimensional ℂ (GlobalTheory.HeckeFamilyMatrices.Z1 Γ w) := by sorry
