-- Prove2me | Theorems.hex_d5.hex_4a.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_sub_trunc_lt
-- name    : GroundTheory.PAdicHodge.Laurent.gaussNorm_sub_trunc_lt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T05:32:20.52419+00:00
-- url     : https://prove2.me/theorems/d54ab05e-681a-5806-b815-c3a7b885dfcd
-- title:
--   Laurent: gauss Norm sub trunc lt
-- statement:
--   The Laurent construction uses the gauss Norm sub trunc lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaPreparation.lean#L408-L419
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaPreparation.lean#L408-L419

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

theorem GroundTheory.PAdicHodge.Laurent.gaussNorm_sub_trunc_lt {ρ : ℝ} {f : ℤ → K} {L H : ℤ} (hρ : 0 < ρ) (h : ConvergesAt f ρ)
    (hf : f ≠ 0) (hout : ∀ n, n ∉ Set.Icc L H → ‖f n‖ * ρ ^ n < gaussNorm f ρ) :
    gaussNorm (f - trunc f (Set.Icc L H)) ρ < gaussNorm f ρ := by sorry
