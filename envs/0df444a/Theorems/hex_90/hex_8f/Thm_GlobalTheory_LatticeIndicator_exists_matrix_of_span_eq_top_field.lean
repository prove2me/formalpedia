-- Prove2me | Theorems.hex_90.hex_8f.Thm_GlobalTheory_LatticeIndicator_exists_matrix_of_span_eq_top_field
-- name    : GlobalTheory.LatticeIndicator.exists_matrix_of_span_eq_top_field
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-24T17:59:51.190489+00:00
-- url     : https://prove2.me/theorems/908f4fd6-94b5-4728-a301-ecf9675790aa
-- title:
--   Lattice Indicator: exists matrix of span eq top field
-- statement:
--   The Lattice Indicator construction uses the exists matrix of span eq top field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ExistsEqSumIndicatorOfRightInvariant.lean#L37-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ExistsEqSumIndicatorOfRightInvariant.lean#L37-L52

import Mathlib
import Definitions.hex_fe.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsEqSumIndicatorOfRightInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory
open GlobalTheory.LatticeIndicator

theorem GlobalTheory.LatticeIndicator.exists_matrix_of_span_eq_top_field {k W n : Type*} [Field k] [AddCommGroup W] [Module k W]
    [Fintype n] [DecidableEq n] (a b : n → W) (ha : Submodule.span k (Set.range a) = ⊤)
    (hb : Submodule.span k (Set.range b) = ⊤) :
    ∃ g : Matrix n n k, g.det ≠ 0 ∧ ∀ j, a j = ∑ i, g i j • b i := by sorry
