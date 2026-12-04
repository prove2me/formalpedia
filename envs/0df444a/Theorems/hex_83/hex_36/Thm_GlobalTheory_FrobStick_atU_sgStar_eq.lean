-- Prove2me | Theorems.hex_83.hex_36.Thm_GlobalTheory_FrobStick_atU_sgStar_eq
-- name    : GlobalTheory.FrobStick.atU_sgStar_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:58:50.396417+00:00
-- url     : https://prove2.me/theorems/8336497a-04cb-5b4d-808a-a6d75aed7f23
-- title:
--   Frob Stick: at U sg Star eq
-- statement:
--   The Frob Stick construction uses the at U sg Star eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SigmaStarCubeWpDerivModelParameterSeries.lean#L46-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SigmaStarCubeWpDerivModelParameterSeries.lean#L46-L56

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

theorem GlobalTheory.FrobStick.atU_sgStar_eq {p : ℕ} [Fact p.Prime] (g : GL3Theta.G1 p) (hL : IsLat g.abelian₂) :
    g.atU (sgStar g.abelian₂) =
      C ((g.C.u⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) * (X * ePhi1 g.lam g.abelian₂ g.C g.wq) := by sorry
