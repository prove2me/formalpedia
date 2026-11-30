-- Prove2me | Theorems.hex_8f.hex_10.Thm_GlobalTheory_EulerSum_hasProd_tsum_finsupp
-- name    : GlobalTheory.EulerSum.hasProd_tsum_finsupp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:08:54.575785+00:00
-- url     : https://prove2.me/theorems/8f1066b5-3eb2-4a50-9707-94b663c95994
-- title:
--   Euler Sum: has Prod tsum finsupp
-- statement:
--   The Euler Sum construction uses the has Prod tsum finsupp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ProdTsumEqTsumIndicatorEnnreal.lean#L162-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ProdTsumEqTsumIndicatorEnnreal.lean#L162-L177

import Mathlib
import Definitions.hex_66.hex_af.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasSumTupleProdOfSummableNormComplex
import Definitions.hex_a9.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TsumExpNegAbsIntLtTop
import Definitions.hex_35.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProdTsumEqTsumIndicatorEnnreal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open scoped ENNReal
open GlobalTheory GlobalTheory.EulerSum
variable {I X : Type} [Zero X]

theorem GlobalTheory.EulerSum.hasProd_tsum_finsupp (f : I → X → ℂ) (hf0 : ∀ v, f v 0 = 1)
    (hsum : Summable fun p : I × {x : X // x ≠ 0} => ‖f p.1 p.2‖) :
    HasProd (fun v => ∑' x, f v x) (∑' l : I →₀ X, l.prod f) := by sorry
