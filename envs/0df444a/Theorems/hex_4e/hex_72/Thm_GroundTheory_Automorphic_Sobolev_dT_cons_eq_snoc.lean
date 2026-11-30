-- Prove2me | Theorems.hex_4e.hex_72.Thm_GroundTheory_Automorphic_Sobolev_dT_cons_eq_snoc
-- name    : GroundTheory.Automorphic.Sobolev.dT_cons_eq_snoc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:51:55.206167+00:00
-- url     : https://prove2.me/theorems/4e727c55-d973-43e4-90f8-88733d1577d7
-- title:
--   Sobolev: d T cons eq snoc
-- statement:
--   The Sobolev construction uses the d T cons eq snoc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCalc.lean#L89-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCalc.lean#L89-L115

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

theorem GroundTheory.Automorphic.Sobolev.dT_cons_eq_snoc {k : ℕ} (a : 𝔼) (w : Fin k → 𝔼) :
    ∀ {f : 𝔼 → ℂ}, ContDiff ℝ ∞ f → dT (Fin.cons a w) f = dT (Fin.snoc w a) f := by sorry
