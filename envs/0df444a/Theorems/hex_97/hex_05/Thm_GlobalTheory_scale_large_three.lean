-- Prove2me | Theorems.hex_97.hex_05.Thm_GlobalTheory_scale_large_three
-- name    : GlobalTheory.scale_large_three
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:28:09.065497+00:00
-- url     : https://prove2.me/theorems/970558ae-4016-44e0-a619-5e27519edadf
-- title:
--   Global Theory: scale large three
-- statement:
--   The Global Theory construction uses the scale large three property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ScaleLargeThree.lean#L7-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ScaleLargeThree.lean#L7-L40

import Mathlib
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_45.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ScaleLargeThree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions
open GlobalTheory

theorem GlobalTheory.scale_large_three (eps : ℝ) (he : 0 < eps) : ∃ x0 : ℝ, ∀ s : Scale, s.eps = eps → x0 ≤ s.x →
    Real.log (4 * s.x) ≤ s.L ∧ 8 ≤ s.X' ∧ 2 ≤ s.x := by sorry
