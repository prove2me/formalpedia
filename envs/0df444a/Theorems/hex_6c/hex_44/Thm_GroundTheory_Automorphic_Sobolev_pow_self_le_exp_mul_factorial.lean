-- Prove2me | Theorems.hex_6c.hex_44.Thm_GroundTheory_Automorphic_Sobolev_pow_self_le_exp_mul_factorial
-- name    : GroundTheory.Automorphic.Sobolev.pow_self_le_exp_mul_factorial
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T04:34:49.084308+00:00
-- url     : https://prove2.me/theorems/6c446cec-0d23-47d8-8559-1efce86d82db
-- title:
--   Sobolev: pow self le exp mul factorial
-- statement:
--   The Sobolev construction uses the pow self le exp mul factorial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoelliptic.lean#L25-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoelliptic.lean#L25-L29

import Mathlib
import Definitions.hex_1e.hex_cb.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoSeries
import Definitions.hex_42.hex_24.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoStep
import Definitions.hex_ca.hex_87.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoGarding
import Definitions.hex_97.hex_39.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoelliptic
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

theorem GroundTheory.Automorphic.Sobolev.pow_self_le_exp_mul_factorial (p : ℕ) :
    (p : ℝ) ^ p ≤ Real.exp 1 ^ p * p.factorial := by sorry
