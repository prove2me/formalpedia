-- Prove2me | Theorems.hex_5f.hex_df.Thm_GroundTheory_Automorphic_Sobolev_coefTerm_le
-- name    : GroundTheory.Automorphic.Sobolev.coefTerm_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:46:30.406484+00:00
-- url     : https://prove2.me/theorems/5fdf6cf6-7b25-4744-817b-0028cd34015b
-- title:
--   Sobolev: coef Term le
-- statement:
--   The Sobolev construction uses the coef Term le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoStep.lean#L28-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoStep.lean#L28-L59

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

theorem GroundTheory.Automorphic.Sobolev.coefTerm_le {B L Ma : ℝ} (hB : 0 ≤ B) (hL : 1 ≤ L) (hMa : 0 ≤ Ma) {p k i q : ℕ}
    (hp : 1 ≤ p) (hk : k ≤ p) (hqi : q + i ≤ p) :
    (k.choose i : ℝ) * (Ma ^ i * i.factorial) * (B * L ^ q * (q : ℝ) ^ q) ≤
      B * L ^ p * (p : ℝ) ^ p * (Ma / L) ^ i := by sorry
