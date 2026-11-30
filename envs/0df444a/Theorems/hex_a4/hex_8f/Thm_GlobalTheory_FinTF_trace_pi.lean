-- Prove2me | Theorems.hex_a4.hex_8f.Thm_GlobalTheory_FinTF_trace_pi
-- name    : GlobalTheory.FinTF.trace_pi
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:15:01.036012+00:00
-- url     : https://prove2.me/theorems/a48f2994-4ab5-559e-b3b0-798a5f2417a8
-- title:
--   Fin TF: trace pi
-- statement:
--   The Fin TF construction uses the trace pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateEigenSubDegreeEq.lean#L111-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateEigenSubDegreeEq.lean#L111-L129

import Mathlib
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_b6.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateEigenSubDegreeEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory GlobalTheory.FinTF
variable {G : Type} [Group G] {W : Type} [AddCommGroup W] [Module ℂ W]

theorem GlobalTheory.FinTF.trace_pi (ι : Type) [Fintype ι] [DecidableEq ι] (V : Type) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (A : (ι → V) →ₗ[ℂ] (ι → V)) :
    LinearMap.trace ℂ (ι → V) A =
      ∑ i, LinearMap.trace ℂ V (LinearMap.proj i ∘ₗ A ∘ₗ LinearMap.single ℂ (fun _ => V) i) := by sorry
