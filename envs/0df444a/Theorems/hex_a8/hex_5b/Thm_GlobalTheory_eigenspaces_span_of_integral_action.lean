-- Prove2me | Theorems.hex_a8.hex_5b.Thm_GlobalTheory_eigenspaces_span_of_integral_action
-- name    : GlobalTheory.eigenspaces_span_of_integral_action
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:21:00.337836+00:00
-- url     : https://prove2.me/theorems/a85b8715-cee7-4004-9aad-cb78ec9da6d0
-- title:
--   Global Theory: eigenspaces span of integral action
-- statement:
--   The Global Theory construction uses the eigenspaces span of integral action property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DvrRepEigenspacesSpanTop.lean#L12-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DvrRepEigenspacesSpanTop.lean#L12-L27

import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_ac.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingHomOfJointEigenvalueStatement
import Definitions.hex_51.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutingSemisimpleEigenspacesSpanStatement
import Definitions.hex_d0.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScalarRepCommuteAndAnnihilateStatement
import Definitions.hex_fa.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSeparableAnnihilatingPolyStatement
import Definitions.hex_a8.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicRingHomUniqueAdicCompleteStatement
import Definitions.hex_3a.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrRepEigenspacesSpanTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
open GlobalTheory

theorem GlobalTheory.eigenspaces_span_of_integral_action : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O], v.Integers O → ∀ (Λ : Type) [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ] [Algebra ℤ_[p] Λ] [Module.Finite ℤ_[p] Λ] [FaithfulSMul ℤ_[p] Λ] (h : ℕ) (ρ : Λ →+* Matrix (Fin h) (Fin h) O), (⨆ σ : Λ →+* O, eig C (⇑ρ) σ) = ⊤ := by sorry
