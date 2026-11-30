-- Prove2me | Theorems.hex_b0.hex_9c.Thm_GlobalTheory_ExpChartExpanding_norm_exp_smul_sub_le
-- name    : GlobalTheory.ExpChartExpanding.norm_exp_smul_sub_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:10:42.79313+00:00
-- url     : https://prove2.me/theorems/b09cd73d-3ccd-5781-91e2-5a9d30d41caf
-- title:
--   Exp Chart Expanding: norm exp smul sub le
-- statement:
--   The Exp Chart Expanding construction uses the norm exp smul sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OrderedProductExpExpandingRealSmul.lean#L28-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OrderedProductExpExpandingRealSmul.lean#L28-L52

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_b8.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrderedProductExpExpandingRealSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants
open GlobalTheory GlobalTheory.ExpChartExpanding
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

theorem GlobalTheory.ExpChartExpanding.norm_exp_smul_sub_le {E : A} (hE : ‖E‖ ≤ 1) {s t t' : ℝ} (ht : t ∈ Set.Icc 0 s)
    (ht' : t' ∈ Set.Icc 0 s) :
    ‖NormedSpace.exp (t • E) - NormedSpace.exp (t' • E) - (t - t') • E‖ ≤
      |t - t'| * (Real.exp s - 1) := by sorry
