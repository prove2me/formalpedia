-- Prove2me | Theorems.hex_55.hex_c9.Thm_GlobalTheory_ReframeSmooth_contDiffOn_inv_cplx
-- name    : GlobalTheory.ReframeSmooth.contDiffOn_inv_cplx
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:58:39.359746+00:00
-- url     : https://prove2.me/theorems/55c9868d-5b19-459a-8713-5c2cc74b0d07
-- title:
--   Reframe Smooth: cont Diff On inv cplx
-- statement:
--   The Reframe Smooth construction uses the cont Diff On inv cplx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffOnReframe.lean#L21-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffOnReframe.lean#L21-L33

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_50.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapMoebiusDenomUnit
import Definitions.hex_c5.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormSmoothOnCover
import Definitions.hex_8f.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnReframe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ReframeSmooth

theorem GlobalTheory.ReframeSmooth.contDiffOn_inv_cplx {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ}
    {M : X → Matrix (Fin n) (Fin n) ℂ} {s : Set X}
    (h : ∀ a b, ContDiffOn ℝ ∞ (fun v => M v a b) s) (hd : ∀ v ∈ s, (M v).det ≠ 0) (a b : Fin n) :
    ContDiffOn ℝ ∞ (fun v => (M v)⁻¹ a b) s := by sorry
