-- Prove2me | Theorems.hex_57.hex_6e.Thm_GlobalTheory_HoweTrivial_mem_image_iff
-- name    : GlobalTheory.HoweTrivial.mem_image_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:56:53.560761+00:00
-- url     : https://prove2.me/theorems/576ec815-ca96-5ad1-8145-af227a8a16f2
-- title:
--   Howe Trivial: mem image iff
-- statement:
--   The Howe Trivial construction uses the mem image iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChainBoundedAndSupProper.lean#L84-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChainBoundedAndSupProper.lean#L84-L95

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

theorem GlobalTheory.HoweTrivial.mem_image_iff (om : G × H →* Module.End ℂ (Y → ℂ)) (hom : ∀ x, ∀ φ ∈ SB Y, om x φ ∈ SB Y)
    {Θ : Representation ℂ H T} {p : SB Y →ₗ[ℂ] ℂ ⊗[ℂ] T}
    (hp : GlobalTheory.Published.IsBigTheta om (Representation.trivial ℂ G ℂ) Θ p) (N : Submodule ℂ (Y → ℂ))
    (hA : Submodule.span ℂ {z | ∃ g, ∃ φ ∈ SB Y, z = om (g, 1) φ - φ} ≤ N)
    (hN : ∀ h, ∀ φ ∈ N, om (1, h) φ ∈ N) (φ : SB Y) :
    TensorProduct.lid ℂ T (p φ) ∈ (image om hom hp.1 N hN).toSubmodule ↔ (φ : Y → ℂ) ∈ N := by sorry
