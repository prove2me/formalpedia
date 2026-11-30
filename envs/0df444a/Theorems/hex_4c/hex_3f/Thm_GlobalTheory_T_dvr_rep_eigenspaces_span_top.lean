-- Prove2me | Theorems.hex_4c.hex_3f.Thm_GlobalTheory_T_dvr_rep_eigenspaces_span_top
-- name    : GlobalTheory.T.dvr_rep_eigenspaces_span_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:58:24.654797+00:00
-- url     : https://prove2.me/theorems/4c3fbb40-7264-46dc-8837-4c5839cbcec1
-- title:
--   T: dvr rep eigenspaces span top
-- statement:
--   The T construction uses the dvr rep eigenspaces span top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DvrRepEigenspacesSpanTopStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DvrRepEigenspacesSpanTopStatement.lean#L7-L8

import Mathlib
import Definitions.hex_3a.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrRepEigenspacesSpanTop
import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_de.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrRepEigenspacesSpanTopStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.dvr_rep_eigenspaces_span_top : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O], v.Integers O → ∀ (Λ : Type) [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ] [Algebra ℤ_[p] Λ] [Module.Finite ℤ_[p] Λ] [FaithfulSMul ℤ_[p] Λ] (h : ℕ) (ρ : Λ →+* Matrix (Fin h) (Fin h) O), (⨆ σ : Λ →+* O, eig C (⇑ρ) σ) = ⊤ := by sorry
