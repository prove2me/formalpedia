-- Prove2me | Theorems.hex_a7.hex_1c.Thm_GlobalTheory_DetHT_pointSt_of
-- name    : GlobalTheory.DetHT.pointSt_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:18:45.062401+00:00
-- url     : https://prove2.me/theorems/a71ceba7-cacc-54d5-ab3c-f5cad2dcc871
-- title:
--   Det HT: point St of
-- statement:
--   The Det HT construction uses the point St of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PointCountOfEigenCovolumeHypotheses.lean#L30-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PointCountOfEigenCovolumeHypotheses.lean#L30-L84

import Mathlib
import Definitions.hex_fb.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducesPl
import Definitions.hex_28.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatSectionFrameInvariance
import Definitions.hex_93.hex_58.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeExistsUniqueOfSamePoint
import Definitions.hex_c2.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsCombAtGMulVec
import Definitions.hex_17.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValueStatementHolds
import Definitions.hex_50.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicFrobeniusPointComparisonStatement
import Definitions.hex_7c.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicPointPeriodRelationStatement
import Definitions.hex_e6.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombinatorialTangentPointConditionStatement
import Definitions.hex_89.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicPointTangentMapFormulaStatement
import Definitions.hex_7c.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeEigenvectorHeightMatrixStatement
import Definitions.hex_ce.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightLatticeBasisOfEigenvectorsStatement
import Definitions.hex_aa.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointCountOfEigenCovolumeHypotheses
import Theorems.hex_24.hex_a2.Thm_GlobalTheory_AdicCompl_isAdicComplete
import Theorems.hex_8b.hex_10.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_IsIntegers_isAdicComplete
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry NumberField IsDedekindDomain
open scoped NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore GlobalTheory.FlatModel GlobalTheory.Toroidal
open GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.VertForm
open GlobalTheory.DetHT
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete
open GlobalTheory.ShFam.Descent
open GlobalTheory GlobalTheory.DetHT

theorem GlobalTheory.DetHT.pointSt_of : BridgeSt → EigSt → CovolSt → PointSt := by sorry
