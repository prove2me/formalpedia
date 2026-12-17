-- Prove2me | Theorems.hex_d3.hex_8c.Thm_PositivityTheory_SiegelWeilFormula_TW_Twu_schr_zero_left
-- name    : PositivityTheory.SiegelWeilFormula.TW.Twu.schr_zero_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:51:31.353391+00:00
-- url     : https://prove2.me/theorems/d38cbf3d-eb84-5455-b1ab-8e69a0737e1f
-- title:
--   Twu: schr zero left
-- statement:
--   The Twu construction uses the schr zero left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/UnipotentBorelTuples/TranslationInvariantFunctionalHaar.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/UnipotentBorelTuples/TranslationInvariantFunctionalHaar.lean#L14-L17

import Definitions.hex_d9.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicFourierRealisesWeylElementStatement
import Definitions.hex_b6.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterInvariantAdelicFormEqMulEvalZeroStatement
import Definitions.hex_90.hex_01.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_DarbouxCharts_TChart
import Definitions.hex_57.hex_e2.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnipotentBorelTuples_TranslationInvariantFunctionalHaar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.TowU
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.TW PositivityTheory.SiegelWeilFormula.TW.Twu
variable {F : Type} [Field F] [NumberField F]

theorem PositivityTheory.SiegelWeilFormula.TW.Twu.schr_zero_left (ψ : AddChar (AF F) ℂ) {κ : Type} [Fintype κ] (y : κ → AF F) (φ : (κ → AF F) → ℂ) :
    schr ψ (0, y) φ = fun x => ψ (x ⬝ᵥ y) * φ x := by sorry
