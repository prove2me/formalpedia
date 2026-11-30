-- Prove2me | Theorems.hex_a6.hex_46.Thm_GlobalTheory_PolarU_haar_polar
-- name    : GlobalTheory.PolarU.haar_polar
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:37:54.982016+00:00
-- url     : https://prove2.me/theorems/a6467249-f71a-5355-800d-8ffc279a67c0
-- title:
--   Polar U: haar polar
-- statement:
--   The Polar U construction uses the haar polar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PolarCoordinatesUnitaryPQDoubleCover.lean#L94-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PolarCoordinatesUnitaryPQDoubleCover.lean#L94-L151

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_cb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousExptPY
import Definitions.hex_64.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverUpqClosureExpTopAndCartanStatement
import Definitions.hex_1f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryPQCoverUnimodularStatement
import Definitions.hex_02.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PolarJacobianBlockDiagConjInvariantStatement
import Definitions.hex_96.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSvdStatement
import Definitions.hex_ac.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnitaryCoverLiftBlockDiagonalStatement
import Definitions.hex_34.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SinhcAdMulVecOfAdSqEigenStatement
import Definitions.hex_21.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdMatSqMulVecAdSqEigenvectorMatrixUnitPStatement
import Definitions.hex_05.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetAdSqEigenvectorMatrixUnitPNeZeroStatement
import Definitions.hex_b9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProdSinhcRootValueOfMatrixUnitPStatement
import Definitions.hex_26.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasDerivAtExpTwoAddSmulSinhcAdjointStatement
import Definitions.hex_4c.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasStrictFDerivAtExpTwoUpperRightBlockElementPStatement
import Definitions.hex_99.hex_63.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SinhcAdjointApplyMatrixUpperRightBlockElementPStatement
import Definitions.hex_fe.hex_32.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetSinhcAdjointUpperRightCoordEqPolJStatement
import Definitions.hex_6e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsContinuousOnPolarLogStatement
import Definitions.hex_8d.hex_70.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHomeomorphicActionOfCoverOnPStatement
import Definitions.hex_ed.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacobianActionUpperRightBlockExpCoordsStatement
import Definitions.hex_8c.hex_96.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MapWithDensityOfJacobianComplexMatricesStatement
import Definitions.hex_af.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousPolarCoordinatesJacobianStatement
import Definitions.hex_ce.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsCompactDetSqrtCoverMaxCompactStatement
import Definitions.hex_ba.hex_86.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsBiinvariantProbabilityOnCompactSubgroupStatement
import Definitions.hex_56.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LintegralHaarEqCompactSubgroupTransversalStatement
import Definitions.hex_27.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PolarCoordinatesUnitaryPQDoubleCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU Matrix MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.PolarU

theorem GlobalTheory.PolarU.haar_polar {p q : ℕ} (T : GrpData p q) :
    ∃ (c : ℝ) (mK : Measure T.G), 0 < c ∧ IsProbabilityMeasure mK ∧ mK (T.Kset)ᶜ = 0 ∧
    (∀ k ∈ T.Kset, Measure.map (fun x => k * x) mK = mK) ∧
    ∀ f : T.G → ENNReal, Measurable f →
      ∫⁻ g, f g ∂T.haar = ENNReal.ofReal c * ∫⁻ B : Fin p → Fin q → ℂ,
          (∫⁻ k, f (k * T.expt (pY B)) ∂mK) * ENNReal.ofReal (polJ (pY B)) := by sorry
