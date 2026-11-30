-- Prove2me | Theorems.hex_a8.hex_58.Thm_GlobalTheory_ExpChartExpanding_norm_sum_smul_le
-- name    : GlobalTheory.ExpChartExpanding.norm_sum_smul_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:10:38.035848+00:00
-- url     : https://prove2.me/theorems/a858e9ca-4647-52d3-8d3e-5dc7852ab74e
-- title:
--   Exp Chart Expanding: norm sum smul le
-- statement:
--   The Exp Chart Expanding construction uses the norm sum smul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OrderedProductExpExpandingRealSmul.lean#L89-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OrderedProductExpExpandingRealSmul.lean#L89-L93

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

theorem GlobalTheory.ExpChartExpanding.norm_sum_smul_le {m : ℕ} (E : Fin m → A) (d : Fin m → ℝ) (hE : ∀ i, ‖E i‖ ≤ 1) :
    ‖∑ i, d i • E i‖ ≤ ∑ i, |d i| := by sorry
