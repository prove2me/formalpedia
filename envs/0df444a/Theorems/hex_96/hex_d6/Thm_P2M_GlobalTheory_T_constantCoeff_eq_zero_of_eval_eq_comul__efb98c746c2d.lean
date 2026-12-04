-- Prove2me | Theorems.hex_96.hex_d6.Thm_P2M_GlobalTheory_T_constantCoeff_eq_zero_of_eval_eq_comul__efb98c746c2d
-- name    : P2M_GlobalTheory_T_constantCoeff_eq_zero_of_eval_eq_comul__efb98c746c2d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:50:28.456874+00:00
-- url     : https://prove2.me/theorems/96d634e5-d3af-5a61-8bf8-6b4cd9cfb16a
-- title:
--   P2 M Global Theory T constant Coeff eq zero of eval eq comul  efb98c746c2d: P2 M Global Theory T constant Coeff eq zero of eval eq comul  efb98c746c2d
-- statement:
--   The P2 M Global Theory T constant Coeff eq zero of eval eq comul  efb98c746c2d construction uses the P2 M Global Theory T constant Coeff eq zero of eval eq comul  efb98c746c2d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantCoeffEqZeroOfEvalEqComulStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantCoeffEqZeroOfEvalEqComulStatement.lean#L9-L10

import Mathlib
import Definitions.hex_07.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffEqZeroOfEvalEqComul
import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_70.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicContinuousEvaluationExistsUniqueSubstNaturaStatement
import Definitions.hex_39.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffEqZeroOfEvalEqComulStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open TensorProduct
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_constantCoeff_eq_zero_of_eval_eq_comul__efb98c746c2d : ∀ (p : ℕ) (O A : Type) [CommRing O] [CommRing A] [Bialgebra O A] [IsAdicComplete (Ideal.span {(p : O)}) O] {d : ℕ} (x : Fin d → A) (E₂ : MvPowerSeries (Fin d ⊕ Fin d) O →ₐ[O] A ⊗[O] A) (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) O), (∀ i, Coalgebra.counit (R := O) (x i) = 0) → IsEval p (Sum.elim (fun i => x i ⊗ₜ[O] (1 : A)) fun i => (1 : A) ⊗ₜ[O] x i) E₂ → (∀ i, E₂ (μ i) = Coalgebra.comul (R := O) (x i)) → ∀ i, constantCoeff (μ i) = 0 := by sorry

alias «GlobalTheory».«T».«constantCoeff_eq_zero_of_eval_eq_comul'» := P2M_GlobalTheory_T_constantCoeff_eq_zero_of_eval_eq_comul__efb98c746c2d
