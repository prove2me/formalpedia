-- Prove2me | Theorems.hex_4e.hex_85.Thm_GlobalTheory_T_quantumMinor_eq_unit_smul_of_range_eq
-- name    : GlobalTheory.T.quantumMinor_eq_unit_smul_of_range_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:49:07.485311+00:00
-- url     : https://prove2.me/theorems/4e85a615-a4b1-53cf-80bd-ac89282b16e3
-- title:
--   T: quantum Minor eq unit smul of range eq
-- statement:
--   The T construction uses the quantum Minor eq unit smul of range eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/QuantumMinorEqUnitSmulOfRangeEqStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/QuantumMinorEqUnitSmulOfRangeEqStatement.lean#L10-L11

import Mathlib
import Definitions.hex_ca.hex_82.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QuantumMinorEqUnitSmulOfRangeEq
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_15.hex_b7.Def_Formalism_RealPlaceAnalysis_StatementKT
import Definitions.hex_5e.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QuantumMinorEqUnitSmulOfRangeEqStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.quantumMinor_eq_unit_smul_of_range_eq : ∀ (A : Type) [Ring A] [Algebra ℂ A] (n t : ℕ) (E : Fin n → Fin n → A) (a a₂ b b₂ : Fin t → Fin n), Formalism.REAL.GlRel E → Function.Injective a → Function.Injective a₂ → Function.Injective b → Function.Injective b₂ → Set.range a = Set.range a₂ → Set.range b = Set.range b₂ → ∃ e : ℂ, ‖e‖ = 1 ∧ ∀ u, Formalism.REAL.qminor E a b u = e • Formalism.REAL.qminor E a₂ b₂ u := by sorry
