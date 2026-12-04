-- Prove2me | Theorems.hex_cc.hex_6e.Thm_GlobalTheory_HoweTrivial_mem_span_of_eq_zero
-- name    : GlobalTheory.HoweTrivial.mem_span_of_eq_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:57:01.957202+00:00
-- url     : https://prove2.me/theorems/cc6e66bf-f8e4-533b-a319-ed9dad235204
-- title:
--   Howe Trivial: mem span of eq zero
-- statement:
--   The Howe Trivial construction uses the mem span of eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChainBoundedAndSupProper.lean#L55-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChainBoundedAndSupProper.lean#L55-L66

import Mathlib
import Definitions.hex_f3.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityUnitary_04890ad4cb16f96d
import Definitions.hex_49.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainBoundedAndSupProper
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.WeilM
open scoped TensorProduct
open GlobalTheory GlobalTheory.HoweTrivial
variable {Y G H T : Type} [Group G] [Group H] [TopologicalSpace Y] [AddCommGroup T] [Module ℂ T]

theorem GlobalTheory.HoweTrivial.mem_span_of_eq_zero (om : G × H →* Module.End ℂ (Y → ℂ)) (hom : ∀ x, ∀ φ ∈ SB Y, om x φ ∈ SB Y)
    {Θ : Representation ℂ H T} {p : SB Y →ₗ[ℂ] ℂ ⊗[ℂ] T}
    (hp : GlobalTheory.Published.IsBigTheta om (Representation.trivial ℂ G ℂ) Θ p) (φ : SB Y) (hφ : p φ = 0) :
    (φ : Y → ℂ) ∈ Submodule.span ℂ {z | ∃ g, ∃ φ ∈ SB Y, z = om (g, 1) φ - φ} := by sorry
