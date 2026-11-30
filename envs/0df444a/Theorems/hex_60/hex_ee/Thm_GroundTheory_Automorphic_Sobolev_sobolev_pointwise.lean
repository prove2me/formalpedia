-- Prove2me | Theorems.hex_60.hex_ee.Thm_GroundTheory_Automorphic_Sobolev_sobolev_pointwise
-- name    : GroundTheory.Automorphic.Sobolev.sobolev_pointwise
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:46:29.118338+00:00
-- url     : https://prove2.me/theorems/60ee4e8d-1b73-486d-80d6-59aca209fa8a
-- title:
--   Sobolev: sobolev pointwise
-- statement:
--   The Sobolev construction uses the sobolev pointwise property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoGarding.lean#L564-L628
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoGarding.lean#L564-L628

import Mathlib
import Definitions.hex_5f.hex_f4.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoBasic
import Definitions.hex_77.hex_88.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCutoff
import Definitions.hex_ca.hex_87.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoGarding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open MeasureTheory SchwartzMap LineDeriv FourierTransform Real
open scoped ContDiff
noncomputable section
variable {n : ℕ}
variable {v : EuclideanSpace ℝ (Fin n) → ℂ}

theorem GroundTheory.Automorphic.Sobolev.sobolev_pointwise : ∃ σ : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ w : EuclideanSpace ℝ (Fin n) → ℂ,
    ContDiff ℝ ∞ w → HasCompactSupport w → ∀ x,
      ‖w x‖ ≤ C * (l2n (hsD 0 w) + l2n (hsD σ w)) := by sorry
