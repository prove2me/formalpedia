-- Prove2me | Theorems.hex_5f.hex_ab.Thm_GlobalTheory_ChartEx_eq_zero_of_ker
-- name    : GlobalTheory.ChartEx.eq_zero_of_ker
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:48:31.20906+00:00
-- url     : https://prove2.me/theorems/5fab4f3f-3fd8-5e5a-b99d-86215843d8ce
-- title:
--   Chart Ex: eq zero of ker
-- statement:
--   The Chart Ex construction uses the eq zero of ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPDivGroupFormalChartOfConnected.lean#L39-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPDivGroupFormalChartOfConnected.lean#L39-L48

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_70.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicContinuousEvaluationExistsUniqueSubstNaturaStatement
import Definitions.hex_b6.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoordinatesOfIsConnectedStatement
import Definitions.hex_c1.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdicCompleteSpanNatCastStatement
import Definitions.hex_d3.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerTensorStatement
import Definitions.hex_25.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSeriesOfCompatibleStatement
import Definitions.hex_c9.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjectiveEvalTmulStatement
import Definitions.hex_39.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffEqZeroOfEvalEqComulStatement
import Definitions.hex_a1.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalChartGroupLawEvalRightUnitStatement
import Definitions.hex_98.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalSwapEqStatement
import Definitions.hex_ec.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AssocEvalStatement
import Definitions.hex_37.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPDivGroupFormalChartOfConnected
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
open GlobalTheory GlobalTheory.ChartEx

theorem GlobalTheory.ChartEx.eq_zero_of_ker {p : ℕ} {O σ : Type} [CommRing O] [IsHausdorff (Ideal.span {(p : O)}) O]
    {A : ℕ → Type} [∀ n, CommRing (A n)] [∀ n, Algebra O (A n)]
    (E : ∀ n, MvPowerSeries σ O →ₐ[O] A n)
    (hker : ∀ m N : ℕ, ∃ n, ∀ f, E n f = 0 → ∀ α : σ →₀ ℕ, α.degree < N → (p : O) ^ m ∣ coeff α f)
    {f : MvPowerSeries σ O} (hf : ∀ n, E n f = 0) : f = 0 := by sorry
