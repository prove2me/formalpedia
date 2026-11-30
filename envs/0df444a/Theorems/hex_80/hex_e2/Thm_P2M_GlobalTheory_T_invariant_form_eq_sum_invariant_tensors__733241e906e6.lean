-- Prove2me | Theorems.hex_80.hex_e2.Thm_P2M_GlobalTheory_T_invariant_form_eq_sum_invariant_tensors__733241e906e6
-- name    : P2M_GlobalTheory_T_invariant_form_eq_sum_invariant_tensors__733241e906e6
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:57:24.449053+00:00
-- url     : https://prove2.me/theorems/80e275eb-f882-4d30-a585-bdfa7b8ee254
-- title:
--   P2 M Global Theory T invariant form eq sum invariant tensors  733241e906e6: P2 M Global Theory T invariant form eq sum invariant tensors  733241e906e6
-- statement:
--   The P2 M Global Theory T invariant form eq sum invariant tensors  733241e906e6 construction uses the P2 M Global Theory T invariant form eq sum invariant tensors  733241e906e6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/InvariantFormEqSumInvariantTensorsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/InvariantFormEqSumInvariantTensorsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_50.hex_10.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_InvariantFormEqSumInvariantTensors
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_e2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_InvariantFormEqSumInvariantTensorsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_invariant_form_eq_sum_invariant_tensors__733241e906e6 : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Γ : Set (Matrix ι ι ℂ)), IsPre Γ → SS Γ → ∀ (n : ℕ) (F : MvPolynomial (ι × ι) ℂ), IsInv Γ F → F.IsHomogeneous n → ∃ l : (Fin n → ι) → (Fin n → ι) → ℂ, (∀ b, ∀ g ∈ Γ, l b ᵥ* tpow n g = l b) ∧ ∀ y : Matrix ι ι ℂ, evC F y = ∑ b, (l b ᵥ* tpow n y) b := by sorry

alias «GlobalTheory».«T».«invariant_form_eq_sum_invariant_tensors'» := P2M_GlobalTheory_T_invariant_form_eq_sum_invariant_tensors__733241e906e6
