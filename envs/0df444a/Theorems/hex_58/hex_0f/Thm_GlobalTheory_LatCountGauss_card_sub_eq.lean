-- Prove2me | Theorems.hex_58.hex_0f.Thm_GlobalTheory_LatCountGauss_card_sub_eq
-- name    : GlobalTheory.LatCountGauss.card_sub_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T19:24:15.019248+00:00
-- url     : https://prove2.me/theorems/580f07e6-5b11-5203-bae0-4c03ae50f9a5
-- title:
--   Lat Count Gauss: card sub eq
-- statement:
--   The Lat Count Gauss construction uses the card sub eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CardStableLatticeSubgroupsEqGaussianBinomial.lean#L71-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CardStableLatticeSubgroupsEqGaussianBinomial.lean#L71-L100

import Mathlib
import Definitions.hex_72.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyTransferEquiv
import Definitions.hex_8d.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_GaussianBinomialFormula
import Definitions.hex_77.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GaussBinomMulProd
import Definitions.hex_81.hex_43.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CycOfPrime
import Definitions.hex_4c.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CardStableLatticeSubgroupsEqGaussianBinomial
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_ThetaTrace_IsRepsModTors_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.LatCountGauss
variable {R : Type} [CommRing R] {A : Type} [AddCommGroup A] [Module R A] (J : Ideal R)

theorem GlobalTheory.LatCountGauss.card_sub_eq (m : ℕ) :
    Nat.card {T : Submodule R A // T ≤ Submodule.torsionBySet R A (J : Set R) ∧ Nat.card T = m} =
      Nat.card {S : Submodule (R ⧸ J) (Submodule.torsionBySet R A (J : Set R)) // Nat.card S = m} := by sorry
