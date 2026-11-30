-- Prove2me | Theorems.hex_a3.hex_c7.Thm_GlobalTheory_TriDiagFrames_inv_entry_mem
-- name    : GlobalTheory.TriDiagFrames.inv_entry_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:47:56.569313+00:00
-- url     : https://prove2.me/theorems/a3c713f6-adc1-5f5b-90b9-9de70d623fb3
-- title:
--   Tri Diag Frames: inv entry mem
-- statement:
--   The Tri Diag Frames construction uses the inv entry mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockTriangularIntegralGramUnitDet.lean#L42-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockTriangularIntegralGramUnitDet.lean#L42-L52

import Mathlib
import Definitions.hex_91.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockTriangularIntegralGramUnitDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open GlobalTheory.TriDiagFrames
variable {K : Type} [Field K]

theorem GlobalTheory.TriDiagFrames.inv_entry_mem {N : ℕ} (w : AbsoluteValue K ℝ) (O : ValuationSubring K)
    (hO : ∀ x, x ∈ O ↔ w x ≤ 1) (M : Matrix (Fin N) (Fin N) K) (hM : ∀ i j, M i j ∈ O)
    (hdet : w M.det = 1) (i j : Fin N) : M⁻¹ i j ∈ O := by sorry
