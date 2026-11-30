-- Prove2me | Theorems.hex_87.hex_fb.Thm_GroundTheory_Automorphic_Sobolev_ofFn_mdir
-- name    : GroundTheory.Automorphic.Sobolev.ofFn_mdir
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:18:42.923976+00:00
-- url     : https://prove2.me/theorems/87fbb453-776c-5f0c-ba50-e7865f0ec0b5
-- title:
--   Sobolev: of Fn mdir
-- statement:
--   The Sobolev construction uses the of Fn mdir property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HarishChandraRegularity/TupleOp.lean#L316-L319
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HarishChandraRegularity/TupleOp.lean#L316-L319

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

theorem GroundTheory.Automorphic.Sobolev.ofFn_mdir (α : Fin n → ℕ) : List.ofFn (mdir α) = mdirList α := by sorry
