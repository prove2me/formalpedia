-- Prove2me | Theorems.hex_d8.hex_be.Thm_GlobalTheory_RiemConst_Jac_addHaar_eq_gram
-- name    : GlobalTheory.RiemConst.Jac.addHaar_eq_gram
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:59:06.746078+00:00
-- url     : https://prove2.me/theorems/d8be3c15-c30c-526b-bfdf-71425a331a5e
-- title:
--   Jac: add Haar eq gram
-- statement:
--   The Jac construction uses the add Haar eq gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannianMeasureLieAlgebraEqSmulMapChartLebesgu.lean#L17-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannianMeasureLieAlgebraEqSmulMapChartLebesgu.lean#L17-L39

import Mathlib
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_04.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PhaseFrame
import Definitions.hex_50.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentHaarRealSUOfMap
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_NormDetStrongContragredientDomRestrictAnnihilato
import Definitions.hex_9b.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialUnitaryLieAlgebraEntriesOrthonormalFrameStatement
import Definitions.hex_68.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewFamilyInnerReEqStrictLowerAddDiagImStatement
import Definitions.hex_4b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewFamilyEqOfStrictLowerOfDiagImStatement
import Definitions.hex_b1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannianMeasureLieAlgebraEqSmulMapChartLebesgu
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Filter Topology GlobalTheory.SUVol GlobalTheory.RiemConst ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates
open scoped ENNReal
noncomputable section
open GlobalTheory GlobalTheory.RiemConst GlobalTheory.RiemConst.Jac

theorem GlobalTheory.RiemConst.Jac.addHaar_eq_gram {ι ι' F G : Type} [Fintype ι] [DecidableEq ι] [Fintype ι']
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [MeasurableSpace G] [BorelSpace G] [FiniteDimensional ℝ G]
    (b : OrthonormalBasis ι' ℝ G) (e : Module.Basis ι ℝ F) (T : F ≃ₗ[ℝ] G) :
    b.toBasis.addHaar = ENNReal.ofReal (Real.sqrt (Matrix.of fun i j =>
      (inner ℝ (T (e i)) (T (e j)) : ℝ)).det) • e.addHaar.map T := by sorry
