-- Prove2me | Theorems.hex_68.hex_4d.Thm_GroundTheory_PAdicHodge_Laurent_UCauchy_convergesAt_of_eventually
-- name    : GroundTheory.PAdicHodge.Laurent.UCauchy.convergesAt_of_eventually
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:23:29.098738+00:00
-- url     : https://prove2.me/theorems/684d86d0-12f7-44fd-9c0a-9ed05caa68ff
-- title:
--   UCauchy: converges At of eventually
-- statement:
--   The UCauchy construction uses the converges At of eventually property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaMittagLeffler.lean#L114-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaMittagLeffler.lean#L114-L129

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_b7.hex_1a.Def_GroundTheory_PAdicHodge_RobbaMittagLeffler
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

theorem GroundTheory.PAdicHodge.Laurent.UCauchy.convergesAt_of_eventually {x : ℕ → ℤ → K} {ρ : ℝ} (hρ : 0 < ρ)
    (h : UCauchy x ρ) {K₁ : ℕ} (hx : ∀ k ≥ K₁, ConvergesAt (x k) ρ) :
    ConvergesAt (limSeq x) ρ := by sorry
