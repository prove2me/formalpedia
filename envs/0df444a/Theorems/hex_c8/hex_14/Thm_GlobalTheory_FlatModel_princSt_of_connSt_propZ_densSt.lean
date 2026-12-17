-- Prove2me | Theorems.hex_c8.hex_14.Thm_GlobalTheory_FlatModel_princSt_of_connSt_propZ_densSt
-- name    : GlobalTheory.FlatModel.princSt_of_connSt_propZ_densSt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:29:02.658837+00:00
-- url     : https://prove2.me/theorems/c8142144-062d-5868-947c-afbb66c51b38
-- title:
--   Flat Model: princ St of conn St prop Z dens St
-- statement:
--   The Flat Model construction uses the princ St of conn St prop Z dens St property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrincipalOfConnectedDensity.lean#L24-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrincipalOfConnectedDensity.lean#L24-L55

import Mathlib
import Definitions.hex_70.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitChartAt
import Definitions.hex_e8.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsDiscreteValuationRingAndFiniteResidueFieldValu
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_f9.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormUniformizerConstantStatement
import Definitions.hex_ae.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TestPointGenericFibreStatement
import Definitions.hex_bb.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChartsNormalProjectiveStatement
import Definitions.hex_50.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChartsNormalProjectiveCoveringStatement
import Definitions.hex_e3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalOfConnectedDensity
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.HTLat.OmegaRank GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore GlobalTheory.LineNorm
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete
open GlobalTheory GlobalTheory.FlatModel

theorem GlobalTheory.FlatModel.princSt_of_connSt_propZ_densSt : ConnSt → GlobalTheory.IndefiniteRowSideFullHecke.SpecialFibreUnits.PropZ → DensSt → PrincSt := by sorry
