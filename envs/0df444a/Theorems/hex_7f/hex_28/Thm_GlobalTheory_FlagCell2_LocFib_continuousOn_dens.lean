-- Prove2me | Theorems.hex_7f.hex_28.Thm_GlobalTheory_FlagCell2_LocFib_continuousOn_dens
-- name    : GlobalTheory.FlagCell2.LocFib.continuousOn_dens
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:30:31.847459+00:00
-- url     : https://prove2.me/theorems/7f284929-794b-5646-a8e5-b8ef71c476e2
-- title:
--   Loc Fib: continuous On dens
-- statement:
--   The Loc Fib construction uses the continuous On dens property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousOnDens.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousOnDens.lean#L26-L28

import Mathlib
import Definitions.hex_58.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BsLApply
import Definitions.hex_4f.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenericPointFlagInCellOfFrameStatement
import Definitions.hex_2a.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenFlagBundleCellAndCoordsRegularStatement
import Definitions.hex_31.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagCellCoordsBijectiveOntoChartProdStatement
import Definitions.hex_0d.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagCellCoordinatesContDiffAtEtaleChartStatement
import Definitions.hex_4e.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackBaseFormFlagCellCoordinatesStatement
import Definitions.hex_ec.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedLineFirstChernFormsPullbackCellStatement
import Definitions.hex_30.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormPartComplComplexPointsInOpenEqZeroStatement
import Definitions.hex_d0.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagRefinementBundleDimEqBaseAddCardAboveDiagonaStatement
import Definitions.hex_cb.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackAevalEvenComplexFormsStatement
import Definitions.hex_25.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopDegreeDensityBaseFormTimesFibreClassStatement
import Definitions.hex_67.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetLIntegralFlagCellFibreDensityEqBaseStatement
import Definitions.hex_68.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormPartEqLintegralImageInjectiveHolomorphicStatement
import Definitions.hex_4b.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormPartSubsetChartEqLintegralImageStatement
import Definitions.hex_94.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlaggedBundleMetricSmoothUnitEtaleChartStatement
import Definitions.hex_0c.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOnDens
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_9f.hex_05.Thm_GlobalTheory_DivisibleUnits_target
import Theorems.hex_f9.hex_9d.Thm_GlobalTheory_FibreFlat_FlatOver_target
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_cd.hex_43.Thm_GlobalTheory_NatMulMemUnitaryExistence_target
import Theorems.hex_fc.hex_0c.Thm_GlobalTheory_ZM_NearBuild_Den_loc
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_2e.hex_d4.Thm_ReciprocityTheory_L2DbarEstimates_F_dens

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.CxForm GlobalTheory.LineForm GlobalTheory.ChernCalc GlobalTheory.FlagCell2
open GlobalTheory.FlagFibre (Low)
open scoped Matrix ContDiff ComplexOrder ENNReal Classical
open GlobalTheory GlobalTheory.FlagCell2 GlobalTheory.FlagCell2.LocFib

theorem GlobalTheory.FlagCell2.LocFib.continuousOn_dens {M : Type} [TopologicalSpace M] {n : ℕ} (A : HolAtlas M n) {α : A.Fld} (hα : A.IsForm α)
    (i : A.ι) : ContinuousOn (fun v => (dens (A.loc α i v)).re) (A.e i).target := by sorry
