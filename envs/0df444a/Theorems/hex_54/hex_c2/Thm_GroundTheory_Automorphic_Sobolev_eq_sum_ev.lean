-- Prove2me | Theorems.hex_54.hex_c2.Thm_GroundTheory_Automorphic_Sobolev_eq_sum_ev
-- name    : GroundTheory.Automorphic.Sobolev.eq_sum_ev
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:45:09.714118+00:00
-- url     : https://prove2.me/theorems/54c2d0c2-dd88-4b4a-8de9-73ea314181a3
-- title:
--   Sobolev: eq sum ev
-- statement:
--   The Sobolev construction uses the eq sum ev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HarishChandraRegularity/TupleOp.lean#L119-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HarishChandraRegularity/TupleOp.lean#L119-L121

import Mathlib
import Definitions.hex_ed.hex_d0.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCalc
import Definitions.hex_61.hex_ff.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_TupleOp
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
open Finset
noncomputable section
variable {n : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin n)

theorem GroundTheory.Automorphic.Sobolev.eq_sum_ev (v : 𝔼) : v = ∑ j, v j • ev j := by sorry
