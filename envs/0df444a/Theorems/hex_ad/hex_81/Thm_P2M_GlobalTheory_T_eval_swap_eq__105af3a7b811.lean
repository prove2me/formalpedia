-- Prove2me | Theorems.hex_ad.hex_81.Thm_P2M_GlobalTheory_T_eval_swap_eq__105af3a7b811
-- name    : P2M_GlobalTheory_T_eval_swap_eq__105af3a7b811
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:50:58.57545+00:00
-- url     : https://prove2.me/theorems/ad8129b2-2c14-5657-a3c7-88887c098cdf
-- title:
--   P2 M Global Theory T eval swap eq  105af3a7b811: P2 M Global Theory T eval swap eq  105af3a7b811
-- statement:
--   The P2 M Global Theory T eval swap eq  105af3a7b811 construction uses the P2 M Global Theory T eval swap eq  105af3a7b811 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvalSwapEqStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvalSwapEqStatement.lean#L9-L10

import Mathlib
import Definitions.hex_e0.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalSwapEq
import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_70.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicContinuousEvaluationExistsUniqueSubstNaturaStatement
import Definitions.hex_98.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalSwapEqStatement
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

theorem P2M_GlobalTheory_T_eval_swap_eq__105af3a7b811 : ∀ (p : ℕ) (O A : Type) [CommRing O] [CommRing A] [Bialgebra O A] [Coalgebra.IsCocomm O A] [IsAdicComplete (Ideal.span {(p : A ⊗[O] A)}) (A ⊗[O] A)] {d : ℕ} (x : Fin d → A) (E₂ : MvPowerSeries (Fin d ⊕ Fin d) O →ₐ[O] A ⊗[O] A) (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) O), (∀ i, ∃ N : ℕ, (p : A) ∣ x i ^ N) → IsEval p (Sum.elim (fun i => x i ⊗ₜ[O] (1 : A)) fun i => (1 : A) ⊗ₜ[O] x i) E₂ → (∀ i, E₂ (μ i) = Coalgebra.comul (R := O) (x i)) → ∀ i, E₂ (swap (μ i)) = E₂ (μ i) := by sorry

alias «GlobalTheory».«T».«eval_swap_eq'» := P2M_GlobalTheory_T_eval_swap_eq__105af3a7b811
