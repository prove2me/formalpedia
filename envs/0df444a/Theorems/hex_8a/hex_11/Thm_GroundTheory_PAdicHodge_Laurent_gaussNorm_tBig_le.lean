-- Prove2me | Theorems.hex_8a.hex_11.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_tBig_le
-- name    : GroundTheory.PAdicHodge.Laurent.gaussNorm_tBig_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:40:07.125846+00:00
-- url     : https://prove2.me/theorems/8a11c70c-6858-5c0e-8a55-acf2ceb81561
-- title:
--   Laurent: gauss Norm t Big le
-- statement:
--   The Laurent construction uses the gauss Norm t Big le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaUnitApprox.lean#L181-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaUnitApprox.lean#L181-L214

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_25.hex_5a.Def_GroundTheory_PAdicHodge_RobbaUnitApprox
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
variable {r s s' μ q' : ℝ} {n₀ : ℕ} {t : ℤ → K}

theorem GroundTheory.PAdicHodge.Laurent.gaussNorm_tBig_le (hq' : 0 < q') (hbig : ∀ x : K, 1 < ‖x‖ → 1 ≤ q' * ‖x‖)
    (hs0 : 0 < s) (hs1 : s < 1) (hs's : s' ≤ s) (hn₀ : q' ≤ s ^ n₀) (hc : ConvergesAt t s)
    (hμ : gaussNorm t s ≤ μ) (hμ1 : μ < 1) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ ≤ s') :
    gaussNorm (tBig t) ρ ≤ (s' / s) ^ n₀ := by sorry
