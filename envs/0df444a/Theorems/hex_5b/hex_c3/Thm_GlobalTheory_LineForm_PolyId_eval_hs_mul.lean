-- Prove2me | Theorems.hex_5b.hex_c3.Thm_GlobalTheory_LineForm_PolyId_eval_hs_mul
-- name    : GlobalTheory.LineForm.PolyId.eval_hs_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:26:57.119456+00:00
-- url     : https://prove2.me/theorems/5bc3164a-67a3-50e9-b376-80f3779f6b7b
-- title:
--   Poly Id: eval hs mul
-- statement:
--   The Poly Id construction uses the eval hs mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlternatingBinomialSumEqPolynomial.lean#L52-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlternatingBinomialSumEqPolynomial.lean#L52-L64

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_cd.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AevalFibPowExplicit
import Definitions.hex_2a.hex_26.Def_ReciprocityTheory_GeometryOfNumbers_PluriharmonicAnalysis_LogDetSt
import Definitions.hex_8c.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingBinomialSumEqPolynomial
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.LineForm
open GlobalTheory GlobalTheory.LineForm GlobalTheory.LineForm.PolyId

theorem GlobalTheory.LineForm.PolyId.eval_hs_mul (a b : ℝ) (n : ℕ) :
    (a - b) * eval ![a + b, a * b] (hs n) = a ^ (n + 1) - b ^ (n + 1) := by sorry
