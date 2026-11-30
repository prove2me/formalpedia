-- Prove2me | Theorems.hex_ab.hex_8e.Thm_GlobalTheory_WeilM_SiegelModel_isUWeilB_complex
-- name    : GlobalTheory.WeilM.SiegelModel.isUWeilB_complex
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:10:42.825748+00:00
-- url     : https://prove2.me/theorems/ab8e6980-1eaf-5250-9e1f-c0097dbd0c41
-- title:
--   Siegel Model: is UWeil B complex
-- statement:
--   The Siegel Model construction uses the is UWeil B complex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/AdelicAdmissibleSmul.lean#L733-L741
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/AdelicAdmissibleSmul.lean#L733-L741

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_4e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocallyConstantSplitOm
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_cc.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AdelicAdmissibleSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix ValuativeRel NumberField
open scoped NNReal Topology
open GlobalTheory GlobalTheory.WeilM GlobalTheory.WeilM.SiegelModel

theorem GlobalTheory.WeilM.SiegelModel.isUWeilB_complex [Invertible (2 : ℝ)] [IsModuleTopology ℝ ℂ] (ψ : AddChar ℝ ℂ) {β : Type} [Fintype β] [DecidableEq β]
    {JB : Matrix β β ℂ} (hB : IsHerm (Complex.conjAe : ℂ →ₐ[ℝ] ℂ) JB) (k : ℤ) :
    IsUWeilB (Complex.conjAe : ℂ →ₐ[ℝ] ℂ) realClass ψ Complex.I (1 : Matrix Empty Empty ℂ) JB (darbZero _ _ _ Empty)
      (argC ^ (2 * k)) (detOm (argC ^ k) JB _) := by sorry
