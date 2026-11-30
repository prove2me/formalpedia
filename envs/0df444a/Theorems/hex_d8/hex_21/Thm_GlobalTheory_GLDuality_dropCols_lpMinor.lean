-- Prove2me | Theorems.hex_d8.hex_21.Thm_GlobalTheory_GLDuality_dropCols_lpMinor
-- name    : GlobalTheory.GLDuality.dropCols_lpMinor
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:38:08.083603+00:00
-- url     : https://prove2.me/theorems/d8219b19-8c68-51a6-836f-3558a3d7c9e2
-- title:
--   GLDuality: drop Cols lp Minor
-- statement:
--   The GLDuality construction uses the drop Cols lp Minor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsMapNablaSqPad.lean#L22-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsMapNablaSqPad.lean#L22-L29

import Mathlib
import Definitions.hex_60.hex_57.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IrreducibleDistinctUnitary
import Definitions.hex_25.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GenericDetPowMulHw
import Definitions.hex_e5.hex_af.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsMapNablaSqPad
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility GlobalTheory.Branching GlobalTheory.GLDuality
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.GLDuality

theorem GlobalTheory.GLDuality.dropCols_lpMinor (r m s : ℕ) (hr : s ≤ r) (hm : s ≤ m) :
    dropCols r m (lpMinor ℂ s hr hr) = lpMinor ℂ s hr hm := by sorry
