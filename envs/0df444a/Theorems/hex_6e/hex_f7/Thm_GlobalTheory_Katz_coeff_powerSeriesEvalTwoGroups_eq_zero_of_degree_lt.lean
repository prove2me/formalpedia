-- Prove2me | Theorems.hex_6e.hex_f7.Thm_GlobalTheory_Katz_coeff_powerSeriesEvalTwoGroups_eq_zero_of_degree_lt
-- name    : GlobalTheory.Katz.coeff_powerSeriesEvalTwoGroups_eq_zero_of_degree_lt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:23:02.117485+00:00
-- url     : https://prove2.me/theorems/6ef70c46-22bf-5278-bfaf-05805181be1e
-- title:
--   Katz: coeff power Series Eval Two Groups eq zero of degree lt
-- statement:
--   The Katz construction uses the coeff power Series Eval Two Groups eq zero of degree lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuasiLogarithmSuccessiveApproximationStep.lean#L19-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuasiLogarithmSuccessiveApproximationStep.lean#L19-L45

import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_cd.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawCoboundaryTwoCoboundaryOneStatement
import Definitions.hex_5e.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoboundaryOneTeichmullerLiftIsCocycleModPStatement
import Definitions.hex_ff.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreePartIntegralDifferentialOfCoboundaryStatement
import Definitions.hex_7d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveFormalGroupCoboundaryHomogeneousStatement
import Definitions.hex_07.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoboundaryEqAdditiveLeadingTermsStatement
import Definitions.hex_24.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawLinearCoeffAdditiveStatement
import Definitions.hex_67.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LazardAdditiveLawWittVectorFractionFieldModPStatement
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPowerSeriesReductionModPrimeRulesStatement
import Definitions.hex_6f.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReductionCommutesFormalGroupLawCoboundariesStatement
import Definitions.hex_4e.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiLogarithmSuccessiveApproximationStep
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
set_option autoImplicit false
open GlobalTheory GlobalTheory.Katz

theorem GlobalTheory.Katz.coeff_powerSeriesEvalTwoGroups_eq_zero_of_degree_lt {R τ : Type} [CommRing R] {d : ℕ}
    (c : MvPowerSeries (Fin d ⊕ Fin d) R) (u v : Fin d → MvPowerSeries τ R)
    (hu : ∀ i, constantCoeff (u i) = 0) (hv : ∀ i, constantCoeff (v i) = 0) (M : ℕ)
    (hc : ∀ α : Fin d ⊕ Fin d →₀ ℕ, α.degree < M → coeff α c = 0) :
    ∀ γ : τ →₀ ℕ, γ.degree < M → coeff γ (at2 c u v) = 0 := by sorry
