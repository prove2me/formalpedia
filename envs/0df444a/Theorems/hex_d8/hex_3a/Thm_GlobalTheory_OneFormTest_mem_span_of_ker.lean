-- Prove2me | Theorems.hex_d8.hex_3a.Thm_GlobalTheory_OneFormTest_mem_span_of_ker
-- name    : GlobalTheory.OneFormTest.mem_span_of_ker
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T06:20:30.297958+00:00
-- url     : https://prove2.me/theorems/d83a5faa-2fb5-5033-9c99-345b51a29f05
-- title:
--   One Form Test: mem span of ker
-- statement:
--   The One Form Test construction uses the mem span of ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMemRangeToF.lean#L36-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMemRangeToF.lean#L36-L68

import Mathlib
import Definitions.hex_20.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneVectorOfMultiplicityOne
import Definitions.hex_b4.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivariantEuclideanComplex
import Definitions.hex_a3.hex_b8.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RationalRowTestKernel
import Definitions.hex_04.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemRangeToF
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module NumberField
open scoped InnerProductSpace Matrix
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx
open GlobalTheory GlobalTheory.OneFormTest
variable {K : Type} [Field K] {σ : K →+* ℂ} {E : Type} [AddCommGroup E] [Module ℂ E]
  {V : Type} [AddCommGroup V] [Module K V]

theorem GlobalTheory.OneFormTest.mem_span_of_ker {H : Type} [AddCommGroup H] [Module ℂ H] {n : ℕ} (ψ : Fin n → E →ₗ[ℂ] ℂ)
    (hψ : ∀ e, (∀ a, ψ a e = 0) → e = 0) (j : V →ₛₗ[σ] H) (hj : Submodule.span ℂ (Set.range j) = ⊤) (Θ : H →ₗ[ℂ] E)
    (h : ∀ x a, ∃ z : K, σ z = ψ a (Θ (j x))) {y : H} (hy : Θ y = 0) :
    y ∈ Submodule.span ℂ (j '' {x | Θ (j x) = 0}) := by sorry
