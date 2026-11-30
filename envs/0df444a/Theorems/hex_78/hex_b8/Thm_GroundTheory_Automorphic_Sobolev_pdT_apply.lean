-- Prove2me | Theorems.hex_78.hex_b8.Thm_GroundTheory_Automorphic_Sobolev_pdT_apply
-- name    : GroundTheory.Automorphic.Sobolev.pdT_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T08:47:58.733804+00:00
-- url     : https://prove2.me/theorems/78b80e4e-15c5-4f86-b829-5e37cb5387fd
-- title:
--   Sobolev: pd T apply
-- statement:
--   The Sobolev construction uses the pd T apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoBasic.lean#L35-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoBasic.lean#L35-L37

import Mathlib
import Definitions.hex_82.hex_e9.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticDiffOp
import Definitions.hex_5f.hex_f4.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open MeasureTheory
open scoped ContDiff
noncomputable section
variable {n : ℕ}

theorem GroundTheory.Automorphic.Sobolev.pdT_apply {k : ℕ} (J : Fin k → Fin n) (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) :
    pdT J f x = iteratedFDeriv ℝ k f x (fun l ↦ ev (J l)) := by sorry
