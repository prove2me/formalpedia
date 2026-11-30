-- Prove2me | Theorems.hex_66.hex_3c.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_interp_le
-- name    : GroundTheory.PAdicHodge.Laurent.gaussNorm_interp_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:20:43.91683+00:00
-- url     : https://prove2.me/theorems/663c88fa-f2ee-4ac1-a8e4-2d46df73c4c5
-- title:
--   Laurent: gauss Norm interp le
-- statement:
--   The Laurent construction uses the gauss Norm interp le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaNewton.lean#L36-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaNewton.lean#L36-L43

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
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
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
open GroundTheory.PAdicHodge.Laurent
variable {a b : ℤ → K} {ρ : ℝ}

theorem GroundTheory.PAdicHodge.Laurent.gaussNorm_interp_le {ρ₁ ρ₂ t : ℝ} (h1 : 0 < ρ₁) (h2 : 0 < ρ₂) (hc1 : ConvergesAt a ρ₁)
    (hc2 : ConvergesAt a ρ₂) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    gaussNorm a (ρ₁ ^ (1 - t) * ρ₂ ^ t) ≤ gaussNorm a ρ₁ ^ (1 - t) * gaussNorm a ρ₂ ^ t := by sorry
