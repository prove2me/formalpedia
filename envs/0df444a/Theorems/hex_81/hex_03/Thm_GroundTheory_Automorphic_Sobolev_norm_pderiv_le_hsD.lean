-- Prove2me | Theorems.hex_81.hex_03.Thm_GroundTheory_Automorphic_Sobolev_norm_pderiv_le_hsD
-- name    : GroundTheory.Automorphic.Sobolev.norm_pderiv_le_hsD
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:21:07.035423+00:00
-- url     : https://prove2.me/theorems/8103b316-de69-426d-b55f-f2ef34465ad3
-- title:
--   Sobolev: norm pderiv le hs D
-- statement:
--   The Sobolev construction uses the norm pderiv le hs D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoGarding.lean#L257-L265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoGarding.lean#L257-L265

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

theorem GroundTheory.Automorphic.Sobolev.norm_pderiv_le_hsD (α : Fin n → ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖pderiv α v x‖ ≤ hsD (mabs α) v x := by sorry
