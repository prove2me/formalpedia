-- Prove2me | Theorems.hex_be.hex_97.Thm_GroundTheory_Automorphic_Sobolev_mdirList_eq_map
-- name    : GroundTheory.Automorphic.Sobolev.mdirList_eq_map
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:46:10.945425+00:00
-- url     : https://prove2.me/theorems/be971b7c-9138-4470-9217-a66a35cdcfb2
-- title:
--   Sobolev: mdir List eq map
-- statement:
--   The Sobolev construction uses the mdir List eq map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HarishChandraRegularity/TupleOp.lean#L312-L314
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HarishChandraRegularity/TupleOp.lean#L312-L314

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

theorem GroundTheory.Automorphic.Sobolev.mdirList_eq_map (α : Fin n → ℕ) :
    mdirList α = ((List.finRange n).flatMap fun i => List.replicate (α i) i).map ev := by sorry
