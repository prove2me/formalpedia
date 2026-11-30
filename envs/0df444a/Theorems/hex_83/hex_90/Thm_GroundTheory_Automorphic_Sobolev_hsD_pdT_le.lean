-- Prove2me | Theorems.hex_83.hex_90.Thm_GroundTheory_Automorphic_Sobolev_hsD_pdT_le
-- name    : GroundTheory.Automorphic.Sobolev.hsD_pdT_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:51:24.727229+00:00
-- url     : https://prove2.me/theorems/8390cbfc-c524-4f80-a1d9-f5cae8f8d1e8
-- title:
--   Sobolev: hs D pd T le
-- statement:
--   The Sobolev construction uses the hs D pd T le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCalc.lean#L282-L287
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCalc.lean#L282-L287

import Mathlib
import Definitions.hex_5f.hex_f4.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoBasic
import Definitions.hex_ed.hex_d0.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCalc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open scoped ContDiff
noncomputable section
variable {n : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin n)

theorem GroundTheory.Automorphic.Sobolev.hsD_pdT_le {f : 𝔼 → ℂ} (hf : ContDiff ℝ ∞ f) (m : ℕ) {k : ℕ} (I : Fin k → Fin n)
    (x : 𝔼) : hsD m (pdT I f) x ≤ hsD (m + k) f x := by sorry
