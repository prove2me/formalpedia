-- Prove2me | Theorems.hex_d7.hex_59.Thm_P2M_GlobalTheory_T_contDiffOn_superconn__e82ed67eadfd
-- name    : P2M_GlobalTheory_T_contDiffOn_superconn__e82ed67eadfd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:51:16.208811+00:00
-- url     : https://prove2.me/theorems/d759dcaa-37cb-58a7-8168-1d915c57de2b
-- title:
--   P2 M Global Theory T cont Diff On superconn  e82ed67eadfd: P2 M Global Theory T cont Diff On superconn  e82ed67eadfd
-- statement:
--   The P2 M Global Theory T cont Diff On superconn  e82ed67eadfd construction uses the P2 M Global Theory T cont Diff On superconn  e82ed67eadfd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffOnSuperconnStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffOnSuperconnStatement.lean#L8-L9

import Mathlib
import Definitions.hex_c8.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnSuperconn
import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_d6.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnSuperconnStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_contDiffOn_superconn__e82ed67eadfd : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ} [FiniteDimensional ℂ E] {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}, IsPeriodMap B τ → ∀ {h : Pt E g → ℝ}, ContDiffOn ℝ ∞ h (cov B g) → (∀ P ∈ cov B g, 0 < h P) → ∀ (β : Fin n → E) (u : ℝ) {σ : Pt E g → Ext (n + n + g)}, ContDiffOn ℝ ∞ σ (cov B g) → ContDiffOn ℝ ∞ (superconn τ h β u σ) (cov B g) := by sorry

alias «GlobalTheory».«T».«contDiffOn_superconn'» := P2M_GlobalTheory_T_contDiffOn_superconn__e82ed67eadfd
