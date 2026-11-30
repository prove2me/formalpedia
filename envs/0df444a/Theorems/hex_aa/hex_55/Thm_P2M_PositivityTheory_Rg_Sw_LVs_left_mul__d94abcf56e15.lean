-- Prove2me | Theorems.hex_aa.hex_55.Thm_P2M_PositivityTheory_Rg_Sw_LVs_left_mul__d94abcf56e15
-- name    : P2M_PositivityTheory_Rg_Sw_LVs_left_mul__d94abcf56e15
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T07:58:35.520537+00:00
-- url     : https://prove2.me/theorems/aa55dc04-e070-52ff-b3fb-695bc9565291
-- title:
--   P2 M Positivity Theory Rg Sw LVs left mul  d94abcf56e15: P2 M Positivity Theory Rg Sw LVs left mul  d94abcf56e15
-- statement:
--   The P2 M Positivity Theory Rg Sw LVs left mul  d94abcf56e15 construction uses the P2 M Positivity Theory Rg Sw LVs left mul  d94abcf56e15 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AnalyticDeterminants/ContDiffOnSecondCayleyBlockEntries.lean#L184-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AnalyticDeterminants/ContDiffOnSecondCayleyBlockEntries.lean#L184-L198

import Mathlib
import Definitions.hex_aa.hex_ae.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_ScalarSectionCompactBlockInvariant
import Definitions.hex_b2.hex_4a.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_ContDiffOnSecondCayleyBlockEntries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ContDiff
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs
open PositivityTheory.Rg.Sw
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem P2M_PositivityTheory_Rg_Sw_LVs_left_mul__d94abcf56e15 (F : M2 n → ℂ) (U : Set (M2 n)) (hU : IsOpen U) (hF : ContDiffOn ℂ ∞ F U) (M x : M2 n)
    (hx : M * x ∈ U) (N : ℕ) (v : Fin N → M2 n) :
    iteratedFDeriv ℂ N (fun y => F (M * y)) x v = iteratedFDeriv ℂ N F (M * x) (fun i => M * v i) := by sorry

alias «PositivityTheory».«Rg».«Sw».«LVs».«left_mul'» := P2M_PositivityTheory_Rg_Sw_LVs_left_mul__d94abcf56e15
