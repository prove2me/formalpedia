-- Prove2me | Theorems.hex_c2.hex_a6.Thm_P2M_GlobalTheory_DetEqv_Transl_map_eq_zero_of_fiber__4365e03fa7db
-- name    : P2M_GlobalTheory_DetEqv_Transl_map_eq_zero_of_fiber__4365e03fa7db
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T12:22:12.582749+00:00
-- url     : https://prove2.me/theorems/c2a682a5-616e-58b5-b705-73f60b45b333
-- title:
--   P2 M Global Theory Det Eqv Transl map eq zero of fiber  4365e03fa7db: P2 M Global Theory Det Eqv Transl map eq zero of fiber  4365e03fa7db
-- statement:
--   The P2 M Global Theory Det Eqv Transl map eq zero of fiber  4365e03fa7db construction uses the P2 M Global Theory Det Eqv Transl map eq zero of fiber  4365e03fa7db property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapEqZeroOfFiberIntegral.lean#L121-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapEqZeroOfFiberIntegral.lean#L121-L148

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_4e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishAt
import Definitions.hex_48.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TranslationInvariantSchwartzBruhatMapFactorsInte
import Definitions.hex_27.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapEqZeroOfFiberIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel GlobalTheory.SplitWeil GlobalTheory.SplitWeil.HaarFactor
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.DetEqv GlobalTheory.DetEqv.Transl
variable {A Z : Type*} [TopologicalSpace Z] [AddCommGroup A] [TopologicalSpace A]
variable [IsTopologicalAddGroup A]
variable [T2Space A] [MeasurableSpace A] [BorelSpace A] (μ : Measure A) [μ.IsAddHaarMeasure]

theorem P2M_GlobalTheory_DetEqv_Transl_map_eq_zero_of_fiber__4365e03fa7db
    (hbasis : ∀ V ∈ 𝓝 (0 : A), ∃ U : AddSubgroup A, IsOpen (U : Set A) ∧ IsCompact (U : Set A) ∧ (U : Set A) ⊆ V)
    (L : SB (A × Z) →ₗ[ℂ] ℂ)
    (hL : ∀ (c : A) (G G' : SB (A × Z)), (∀ u z, G'.1 (u, z) = G.1 (u + c, z)) → L G' = L G)
    (G : SB (A × Z)) (hG : ∀ z, ∫ a, G.1 (a, z) ∂μ = 0) : L G = 0 := by sorry

alias «GlobalTheory».«DetEqv».«Transl».«map_eq_zero_of_fiber'» := P2M_GlobalTheory_DetEqv_Transl_map_eq_zero_of_fiber__4365e03fa7db
