-- Prove2me | Theorems.hex_ad.hex_23.Thm_GlobalTheory_T_contDiffAt_two_of_differentiableOn_open
-- name    : GlobalTheory.T.contDiffAt_two_of_differentiableOn_open
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:27:02.298178+00:00
-- url     : https://prove2.me/theorems/ad238d4a-6d1e-4ced-9100-c6bce98b013b
-- title:
--   T: cont Diff At two of differentiable On open
-- statement:
--   The T construction uses the cont Diff At two of differentiable On open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffAtTwoOfDifferentiableOnOpenStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffAtTwoOfDifferentiableOnOpenStatement.lean#L6-L7

import Mathlib
import Definitions.hex_0b.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffAtTwoOfDifferentiableOnOpen
import Mathlib
import Definitions.hex_52.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffAtTwoOfDifferentiableOnOpenStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.contDiffAt_two_of_differentiableOn_open : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → ℂ} {W : Set E} {w : E}, IsOpen W → w ∈ W → DifferentiableOn ℂ f W → ContDiffAt ℂ 2 f w := by sorry
