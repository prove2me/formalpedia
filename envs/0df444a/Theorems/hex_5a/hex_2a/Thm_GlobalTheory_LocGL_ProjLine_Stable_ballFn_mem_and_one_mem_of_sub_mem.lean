-- Prove2me | Theorems.hex_5a.hex_2a.Thm_GlobalTheory_LocGL_ProjLine_Stable_ballFn_mem_and_one_mem_of_sub_mem
-- name    : GlobalTheory.LocGL.ProjLine.Stable.ballFn_mem_and_one_mem_of_sub_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:43:53.736434+00:00
-- url     : https://prove2.me/theorems/5a2a1a69-d4e1-597a-9e1c-e5095728537c
-- title:
--   Stable: ball Fn mem and one mem of sub mem
-- statement:
--   The Stable construction uses the ball Fn mem and one mem of sub mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BallFnMemAndOneMemOfSubMem.lean#L41-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BallFnMemAndOneMemOfSubMem.lean#L41-L112

import Mathlib
import Definitions.hex_0a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqSumBallFn
import Definitions.hex_ca.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BallFnMemAndOneMemOfSubMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel OnePoint GlobalTheory.LocGL.ProjLine
open GlobalTheory GlobalTheory.LocGL GlobalTheory.LocGL.ProjLine
variable {k : Type} [Field k] [ValuativeRel k]

theorem GlobalTheory.LocGL.ProjLine.Stable.ballFn_mem_and_one_mem_of_sub_mem (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (S : Submodule ℂ (OnePoint k → ℂ)) (hS : Stable S) (ϖ : k)
    (hϖ : valuation k ϖ = uniformizer k) (h : ballFn 0 ϖ - ballFn 1 ϖ ∈ S) :
    ballFn (0 : k) 1 ∈ S ∧ (fun _ => (1 : ℂ)) ∈ S := by sorry
