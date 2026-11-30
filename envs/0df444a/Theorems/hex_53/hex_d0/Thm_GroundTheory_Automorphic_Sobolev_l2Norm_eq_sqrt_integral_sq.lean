-- Prove2me | Theorems.hex_53.hex_d0.Thm_GroundTheory_Automorphic_Sobolev_l2Norm_eq_sqrt_integral_sq
-- name    : GroundTheory.Automorphic.Sobolev.l2Norm_eq_sqrt_integral_sq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:02:26.3408+00:00
-- url     : https://prove2.me/theorems/53d06eee-5259-4bec-9458-8ea98f468197
-- title:
--   Sobolev: l2 Norm eq sqrt integral sq
-- statement:
--   The Sobolev construction uses the l2 Norm eq sqrt integral sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCutoff.lean#L104-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCutoff.lean#L104-L112

import Mathlib
import Definitions.hex_5f.hex_f4.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoBasic
import Definitions.hex_77.hex_88.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCutoff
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
open scoped ContDiff Nat
noncomputable section
variable {n : ℕ}

theorem GroundTheory.Automorphic.Sobolev.l2Norm_eq_sqrt_integral_sq {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemLp f 2 volume) :
    l2n f = Real.sqrt (∫ x, f x ^ 2) := by sorry
