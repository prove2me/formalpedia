-- Prove2me | Theorems.hex_af.hex_95.Thm_GlobalTheory_TorsionForm_Gauge_frameAt_apply
-- name    : GlobalTheory.TorsionForm.Gauge.frameAt_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:42:16.1188+00:00
-- url     : https://prove2.me/theorems/af954794-aca6-489d-8395-d968354a05fa
-- title:
--   Gauge: frame At apply
-- statement:
--   The Gauge construction uses the frame At apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameAtApply.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameAtApply.lean#L23-L24

import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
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
open Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}

theorem GlobalTheory.TorsionForm.Gauge.frameAt_apply (n : ℕ) (τ : E → Matrix (Fin g) (Fin g) ℂ) (γ : Sp g) (b : E)
    (w : Ext (n + n + g)) : frameAt n τ γ b w = frameMap n (den γ (τ b)) w := by sorry
