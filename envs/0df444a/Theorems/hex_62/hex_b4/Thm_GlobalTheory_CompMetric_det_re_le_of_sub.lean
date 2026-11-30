-- Prove2me | Theorems.hex_62.hex_b4.Thm_GlobalTheory_CompMetric_det_re_le_of_sub
-- name    : GlobalTheory.CompMetric.det_re_le_of_sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:01:32.133602+00:00
-- url     : https://prove2.me/theorems/62b4747d-d986-4c56-9b06-20d6b747ef58
-- title:
--   Comp Metric: det re le of sub
-- statement:
--   The Comp Metric construction uses the det re le of sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComparableHermitianFormsDetBounds.lean#L21-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComparableHermitianFormsDetBounds.lean#L21-L31

import Mathlib
import Definitions.hex_d2.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_StarInvMulVecDotProductMulVecInvMulVec
import Definitions.hex_96.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComparableHermitianFormsDetBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexOrder Matrix MatrixOrder
open GlobalTheory GlobalTheory.CompMetric

theorem GlobalTheory.CompMetric.det_re_le_of_sub {n k : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ} {c : ℝ} (hc : 0 ≤ c)
    (hA : A.PosDef) (h : (((c : ℂ) • B) - A).PosSemidef) (P : Matrix (Fin n) (Fin k) ℂ) :
    (P.conjTranspose * A * P).det.re ≤ c ^ k * (P.conjTranspose * B * P).det.re := by sorry
