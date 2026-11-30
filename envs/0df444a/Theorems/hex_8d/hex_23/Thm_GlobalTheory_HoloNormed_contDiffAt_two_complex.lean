-- Prove2me | Theorems.hex_8d.hex_23.Thm_GlobalTheory_HoloNormed_contDiffAt_two_complex
-- name    : GlobalTheory.HoloNormed.contDiffAt_two_complex
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:41:20.734955+00:00
-- url     : https://prove2.me/theorems/8d233be7-9d04-4f24-bb05-5d487a0e2ea4
-- title:
--   Holo Normed: cont Diff At two complex
-- statement:
--   The Holo Normed construction uses the cont Diff At two complex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffAtTwoOfDifferentiableOnOpen.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffAtTwoOfDifferentiableOnOpen.lean#L8-L10

import Mathlib
import Definitions.hex_dd.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOnFderiv
import Definitions.hex_0b.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffAtTwoOfDifferentiableOnOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory GlobalTheory.HoloNormed

theorem GlobalTheory.HoloNormed.contDiffAt_two_complex {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → ℂ} {W : Set E} {w : E}
    (hW : IsOpen W) (hw : w ∈ W) (hf : DifferentiableOn ℂ f W) : ContDiffAt ℂ 2 f w := by sorry
