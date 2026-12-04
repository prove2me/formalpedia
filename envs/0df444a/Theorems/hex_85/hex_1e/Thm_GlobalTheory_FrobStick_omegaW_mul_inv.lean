-- Prove2me | Theorems.hex_85.hex_1e.Thm_GlobalTheory_FrobStick_omegaW_mul_inv
-- name    : GlobalTheory.FrobStick.omegaW_mul_inv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T02:01:24.793925+00:00
-- url     : https://prove2.me/theorems/851e6d4b-9e05-58ec-b6f1-c2bb39ee33f0
-- title:
--   Frob Stick: omega W mul inv
-- statement:
--   The Frob Stick construction uses the omega W mul inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SigmaStarCubeWpDerivModelParameterSeries.lean#L18-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SigmaStarCubeWpDerivModelParameterSeries.lean#L18-L44

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_f3.hex_ce.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_TheoremOfCubeOfAdditionFormulas
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_d5.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TaylorSeriesInParameterRescaleOfAlgebraic
import Definitions.hex_a1.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SigmaStarSquareQuotientInModelParameter
import Definitions.hex_af.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ColA
import Definitions.hex_7b.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeierstrassPFormalGroupLogUniformises
import Definitions.hex_ea.hex_78.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SigmaStarCubeWpDerivModelParameterSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.EvenTheta
open scoped BigOperators
open GlobalTheory GlobalTheory.FrobStick
open PowerSeries

theorem GlobalTheory.FrobStick.omegaW_mul_inv {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℂ_[p]) (wq : PowerSeries ℂ_[p])
    (hwq : IsWq W wq) :
    omegaW W wq * (wq⁻¹ * (C W.a₁ * X + C W.a₃ * X ^ 3 * wq - 2)) =
      X * derivative ℂ_[p] wq⁻¹ - 2 * wq⁻¹ ∧ omegaW W wq ≠ 0 := by sorry
