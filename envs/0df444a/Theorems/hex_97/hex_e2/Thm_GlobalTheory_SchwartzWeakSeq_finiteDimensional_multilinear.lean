-- Prove2me | Theorems.hex_97.hex_e2.Thm_GlobalTheory_SchwartzWeakSeq_finiteDimensional_multilinear
-- name    : GlobalTheory.SchwartzWeakSeq.finiteDimensional_multilinear
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:04:44.657868+00:00
-- url     : https://prove2.me/theorems/97e2883b-0627-42f9-9caa-ea605ab19566
-- title:
--   Schwartz Weak Seq: finite Dimensional multilinear
-- statement:
--   The Schwartz Weak Seq construction uses the finite Dimensional multilinear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeakBoundedSchwartzTendsto.lean#L21-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeakBoundedSchwartzTendsto.lean#L21-L29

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

theorem GlobalTheory.SchwartzWeakSeq.finiteDimensional_multilinear {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (n : ℕ) :
    FiniteDimensional ℂ (ContinuousMultilinearMap ℝ (fun _ : Fin n => V) ℂ) := by sorry
