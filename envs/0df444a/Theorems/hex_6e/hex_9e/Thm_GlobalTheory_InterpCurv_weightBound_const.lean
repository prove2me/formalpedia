-- Prove2me | Theorems.hex_6e.hex_9e.Thm_GlobalTheory_InterpCurv_weightBound_const
-- name    : GlobalTheory.InterpCurv.weightBound_const
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:30:16.360481+00:00
-- url     : https://prove2.me/theorems/6e9ecd9c-051e-53ac-bcc0-f4b54d7eccf4
-- title:
--   Interp Curv: weight Bound const
-- statement:
--   The Interp Curv construction uses the weight Bound const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightBoundConst.lean#L21-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightBoundConst.lean#L21-L30

import Mathlib
import Definitions.hex_e6.hex_e1.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HermitianInterpolation
import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HermFrame
noncomputable section
open GlobalTheory GlobalTheory.InterpCurv

theorem GlobalTheory.InterpCurv.weightBound_const {ι : Type} [Fintype ι] (K Cμ : ℝ) (U : Set (ι → ℂ))
    (r : (ι → ℂ) → ℝ) (G : (ι → ℂ) → Matrix ι ι ℂ) {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    WeightBound K Cμ U r (fun _ => c) G := by sorry
