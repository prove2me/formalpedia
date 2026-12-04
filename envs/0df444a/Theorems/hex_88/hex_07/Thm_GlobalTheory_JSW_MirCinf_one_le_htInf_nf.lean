-- Prove2me | Theorems.hex_88.hex_07.Thm_GlobalTheory_JSW_MirCinf_one_le_htInf_nf
-- name    : GlobalTheory.JSW.MirCinf.one_le_htInf_nf
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:34:24.907078+00:00
-- url     : https://prove2.me/theorems/88076d28-9239-572f-be3c-cca0f6fa41a6
-- title:
--   Mir Cinf: one le ht Inf nf
-- statement:
--   The Mir Cinf construction uses the one le ht Inf nf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsKernelOperatorRowFrequencyColumnTranslate.lean#L172-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsKernelOperatorRowFrequencyColumnTranslate.lean#L172-L175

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

theorem GlobalTheory.JSW.MirCinf.one_le_htInf_nf (y : GL (Fin n) (Cinf E)) : 1 ≤ htInf y := by sorry
