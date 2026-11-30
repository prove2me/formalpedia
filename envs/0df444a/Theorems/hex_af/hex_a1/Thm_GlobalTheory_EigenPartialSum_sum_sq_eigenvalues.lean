-- Prove2me | Theorems.hex_af.hex_a1.Thm_GlobalTheory_EigenPartialSum_sum_sq_eigenvalues
-- name    : GlobalTheory.EigenPartialSum.sum_sq_eigenvalues
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T04:03:05.782691+00:00
-- url     : https://prove2.me/theorems/afa1b5e3-256e-5aca-b702-fbdb17a9da75
-- title:
--   Eigen Partial Sum: sum sq eigenvalues
-- statement:
--   The Eigen Partial Sum construction uses the sum sq eigenvalues property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AbsSumEigenvaluesNoncompactPartLe.lean#L52-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AbsSumEigenvaluesNoncompactPartLe.lean#L52-L66

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_8d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AbsSumEigenvaluesNoncompactPartLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants
open GlobalTheory GlobalTheory.EigenPartialSum

theorem GlobalTheory.EigenPartialSum.sum_sq_eigenvalues {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℂ) (hY : Y.IsHermitian) :
    ∑ j, hY.eigenvalues j ^ 2 = hs Y := by sorry
