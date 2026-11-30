-- Prove2me | Theorems.hex_9a.hex_45.Thm_GroundTheory_PAdicHodge_Laurent_norm_geom_term_le
-- name    : GroundTheory.PAdicHodge.Laurent.norm_geom_term_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:57:13.508964+00:00
-- url     : https://prove2.me/theorems/9a457d13-cdb6-4b64-8fee-ed2bf28e3b91
-- title:
--   Laurent: norm geom term le
-- statement:
--   The Laurent construction uses the norm geom term le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaBounded.lean#L49-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaBounded.lean#L49-L52

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_c3.hex_4b.Def_GroundTheory_PAdicHodge_PerfectoidField
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Laurent
variable {a b u : ℤ → K} {ρ : ℝ}

theorem GroundTheory.PAdicHodge.Laurent.norm_geom_term_le (hρ : 0 < ρ) (hu : ConvergesAt u ρ) (k : ℕ) (n : ℤ) :
    ‖(-1) ^ k * cpow u k n‖ ≤ gaussNorm u ρ ^ k / ρ ^ n := by sorry
