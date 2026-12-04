-- Prove2me | Theorems.hex_d8.hex_07.Thm_GlobalTheory_JSW_MirCinf_dualVecInf_apply
-- name    : GlobalTheory.JSW.MirCinf.dualVecInf_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:36:22.126568+00:00
-- url     : https://prove2.me/theorems/d807ca4e-1964-5b22-96d6-4406b42d7aaa
-- title:
--   Mir Cinf: dual Vec Inf apply
-- statement:
--   The Mir Cinf construction uses the dual Vec Inf apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsKernelOperatorRowFrequencyColumnTranslate.lean#L140-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsKernelOperatorRowFrequencyColumnTranslate.lean#L140-L141

import Mathlib
import Definitions.hex_df.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OnMatInfOfIsUnit
import Definitions.hex_54.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKerOpRowFreqColGL
import Definitions.hex_63.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentLowerRowsLeviSetClosedSubgroup
import Definitions.hex_b1.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsArchimedeanRapidKernelOperatorFinsetSum
import Definitions.hex_40.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKernelOperatorRowFrequencyColumnTranslate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.JSW GlobalTheory.JSW.MirCinf MeasureTheory
open scoped FourierTransform ContDiff
noncomputable section
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.MirCinf
variable {E : Type} [Field E] [NumberField E] {n : ℕ}

theorem GlobalTheory.JSW.MirCinf.dualVecInf_apply (ζ : (Fin n → Cinf E) →L[ℝ] ℝ) (j : Fin n) (w : InfinitePlace E) :
    dualVecInf E n ζ j w = (-(ζ (unitVecInf j w 1) : ℂ) + Complex.I * (ζ (unitVecInf j w Complex.I) : ℂ)) / 2 := by sorry
