-- Prove2me | Theorems.hex_d5.hex_f0.Thm_GroundTheory_PAdicHodge_Laurent_tendsto_pow_succ_mul
-- name    : GroundTheory.PAdicHodge.Laurent.tendsto_pow_succ_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T05:32:18.206638+00:00
-- url     : https://prove2.me/theorems/d5f059ea-529d-5943-af1f-5d9bccb3e424
-- title:
--   Laurent: tendsto pow succ mul
-- statement:
--   The Laurent construction uses the tendsto pow succ mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaPreparation.lean#L292-L295
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaPreparation.lean#L292-L295

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_84.hex_ea.Def_GroundTheory_PAdicHodge_RobbaDivision
import Definitions.hex_ec.hex_d1.Def_GroundTheory_PAdicHodge_RobbaPreparation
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
variable {τ₁ τ₂ : ℝ} {L H : ℤ} {f : ℤ → K} {F₁ F₂ lam : ℝ}

theorem GroundTheory.PAdicHodge.Laurent.tendsto_pow_succ_mul {lam F : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) :
    Tendsto (fun k : ℕ => lam ^ (k + 1) * F) atTop (𝓝 0) := by sorry
