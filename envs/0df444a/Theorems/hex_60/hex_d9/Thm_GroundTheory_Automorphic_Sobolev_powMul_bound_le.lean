-- Prove2me | Theorems.hex_60.hex_d9.Thm_GroundTheory_Automorphic_Sobolev_powMul_bound_le
-- name    : GroundTheory.Automorphic.Sobolev.powMul_bound_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:47:15.332523+00:00
-- url     : https://prove2.me/theorems/60d9985b-992d-45d2-af21-cc1c33f697ba
-- title:
--   Sobolev: pow Mul bound le
-- statement:
--   The Sobolev construction uses the pow Mul bound le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoStep.lean#L13-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoStep.lean#L13-L26

import Mathlib
import Definitions.hex_b2.hex_0d.Def_GroundTheory_AutomorphicForms_PartialDifferential_SqrtSumPdTMulSubLe
import Definitions.hex_42.hex_24.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open MeasureTheory Finset
open scoped ContDiff
noncomputable section
variable {n : ℕ}

theorem GroundTheory.Automorphic.Sobolev.powMul_bound_le {B L : ℝ} (hB : 0 ≤ B) (hL : 1 ≤ L) {p q i : ℕ} (hp : 1 ≤ p)
    (hq : q + 1 ≤ p) (hqi : q + i ≤ p) :
    (p : ℝ) ^ i * (B * L ^ q * (q : ℝ) ^ q) ≤ B * L ^ (p - 1) * (p : ℝ) ^ p := by sorry
