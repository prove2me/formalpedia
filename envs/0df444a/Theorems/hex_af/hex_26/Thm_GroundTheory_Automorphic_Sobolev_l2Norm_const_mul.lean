-- Prove2me | Theorems.hex_af.hex_26.Thm_GroundTheory_Automorphic_Sobolev_l2Norm_const_mul
-- name    : GroundTheory.Automorphic.Sobolev.l2Norm_const_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:02:34.406044+00:00
-- url     : https://prove2.me/theorems/af266f01-415a-4284-b396-ecbf2cbd5590
-- title:
--   Sobolev: l2 Norm const mul
-- statement:
--   The Sobolev construction uses the l2 Norm const mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCutoff.lean#L97-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCutoff.lean#L97-L102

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

theorem GroundTheory.Automorphic.Sobolev.l2Norm_const_mul (c : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    l2n (fun x ↦ c * f x) = |c| * l2n f := by sorry
