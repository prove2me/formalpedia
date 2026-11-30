-- Prove2me | Theorems.hex_52.hex_2b.Thm_GlobalTheory_MatDeriv_hasFDerivAt_det
-- name    : GlobalTheory.MatDeriv.hasFDerivAt_det
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:01:14.493782+00:00
-- url     : https://prove2.me/theorems/522b0b4f-05d4-5b1d-9e8f-79ddd6a4f954
-- title:
--   Mat Deriv: has FDeriv At det
-- statement:
--   The Mat Deriv construction uses the has FDeriv At det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FderivDetEqTraceAdjugate.lean#L32-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FderivDetEqTraceAdjugate.lean#L32-L43

import Mathlib
import Definitions.hex_bc.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WirtConst
import Definitions.hex_dc.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FderivDetEqTraceAdjugate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.MatDeriv
open scoped Topology
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MatDeriv

theorem GlobalTheory.MatDeriv.hasFDerivAt_det {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
    (B : E → Matrix (Fin n) (Fin n) ℂ) (w : E)
    (hB : ∀ a b, DifferentiableAt ℝ (fun w' => B w' a b) w) :
    HasFDerivAt (fun w' => (B w').det)
      (∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) •
        ∑ i, (∏ j ∈ Finset.univ.erase i, B w (σ j) j) • fderiv ℝ (fun w' => B w' (σ i) i) w) w := by sorry
