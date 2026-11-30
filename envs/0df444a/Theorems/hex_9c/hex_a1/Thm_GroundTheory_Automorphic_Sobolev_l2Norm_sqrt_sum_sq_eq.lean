-- Prove2me | Theorems.hex_9c.hex_a1.Thm_GroundTheory_Automorphic_Sobolev_l2Norm_sqrt_sum_sq_eq
-- name    : GroundTheory.Automorphic.Sobolev.l2Norm_sqrt_sum_sq_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:08:06.486902+00:00
-- url     : https://prove2.me/theorems/9ca1aa52-ce29-483f-ae99-be6fdbedaa59
-- title:
--   Sobolev: l2 Norm sqrt sum sq eq
-- statement:
--   The Sobolev construction uses the l2 Norm sqrt sum sq eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCutoff.lean#L114-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCutoff.lean#L114-L133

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

theorem GroundTheory.Automorphic.Sobolev.l2Norm_sqrt_sum_sq_eq {ι : Type*} [Fintype ι] (F : ι → EuclideanSpace ℝ (Fin n) → ℝ)
    (hF : ∀ i, MemLp (F i) 2 volume) :
    l2n (fun x ↦ Real.sqrt (∑ i, F i x ^ 2)) = Real.sqrt (∑ i, l2n (F i) ^ 2) := by sorry
