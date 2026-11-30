-- Prove2me | Theorems.hex_51.hex_b2.Thm_GroundTheory_PAdicHodge_mk_seriesEval_eq_truncEval
-- name    : GroundTheory.PAdicHodge.mk_seriesEval_eq_truncEval
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:10:43.75198+00:00
-- url     : https://prove2.me/theorems/51b2705e-42ae-51e2-9b83-faf65a5f2436
-- title:
--   PAdic Hodge: mk series Eval eq trunc Eval
-- statement:
--   The PAdic Hodge construction uses the mk series Eval eq trunc Eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/LogMul.lean#L138-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/LogMul.lean#L138-L143

import Mathlib
import Definitions.hex_ae.hex_20.Def_GroundTheory_PAdicHodge_BdRSeries
import Definitions.hex_7d.hex_d8.Def_GroundTheory_PAdicHodge_LogMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open PowerSeries
variable {B : Type*} [CommRing B] [Algebra ℚ B] {I : Ideal B} [IsAdicComplete I B]

theorem GroundTheory.PAdicHodge.mk_seriesEval_eq_truncEval {z : B} (hz : z ∈ I) (f : ℚ⟦X⟧) (n : ℕ) :
    Ideal.Quotient.mk (I ^ n) (seriesEval I z hz f) =
      truncEval (Ideal.Quotient.mk (I ^ n) z) (pow_mk_eq_zero I hz n) f := by sorry
