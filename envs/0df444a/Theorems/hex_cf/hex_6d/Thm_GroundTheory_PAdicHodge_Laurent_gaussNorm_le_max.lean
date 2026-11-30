-- Prove2me | Theorems.hex_cf.hex_6d.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_le_max
-- name    : GroundTheory.PAdicHodge.Laurent.gaussNorm_le_max
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:02:34.3648+00:00
-- url     : https://prove2.me/theorems/cf6df8e4-ebf9-49eb-8eff-c4bbde870758
-- title:
--   Laurent: gauss Norm le max
-- statement:
--   The Laurent construction uses the gauss Norm le max property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaNewton.lean#L45-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaNewton.lean#L45-L58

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

theorem GroundTheory.PAdicHodge.Laurent.gaussNorm_le_max {ρ₁ ρ₂ : ℝ} (h1 : 0 < ρ₁) (hle1 : ρ₁ ≤ ρ) (hle2 : ρ ≤ ρ₂)
    (hc1 : ConvergesAt a ρ₁) (hc2 : ConvergesAt a ρ₂) :
    gaussNorm a ρ ≤ max (gaussNorm a ρ₁) (gaussNorm a ρ₂) := by sorry
