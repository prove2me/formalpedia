-- Prove2me | Theorems.hex_62.hex_d5.Thm_GlobalTheory_SchwartzWeakSeq_tendsto_of_forall_clm
-- name    : GlobalTheory.SchwartzWeakSeq.tendsto_of_forall_clm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:18:21.572815+00:00
-- url     : https://prove2.me/theorems/62d593d4-e06a-5446-a942-7facdbdf5c30
-- title:
--   Schwartz Weak Seq: tendsto of forall clm
-- statement:
--   The Schwartz Weak Seq construction uses the tendsto of forall clm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeakBoundedSchwartzTendsto.lean#L9-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeakBoundedSchwartzTendsto.lean#L9-L19

import Mathlib
import Definitions.hex_61.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousIteratedFDerivApply
import Definitions.hex_31.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeakBoundedSchwartzTendsto
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory
open GlobalTheory.SchwartzWeakSeq

theorem GlobalTheory.SchwartzWeakSeq.tendsto_of_forall_clm {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]
    [FiniteDimensional ℂ G] {a : ℕ → G} {a₀ : G}
    (h : ∀ φ : G →L[ℂ] ℂ, Tendsto (fun j => φ (a j)) atTop (𝓝 (φ a₀))) :
    Tendsto a atTop (𝓝 a₀) := by sorry
