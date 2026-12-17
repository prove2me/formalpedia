-- Prove2me | Theorems.hex_9d.hex_a9.Thm_GlobalTheory_FlatModel_glueSt_of
-- name    : GlobalTheory.FlatModel.glueSt_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:29:54.929684+00:00
-- url     : https://prove2.me/theorems/9da901fa-bd54-5d24-ba70-c90ef4e49a6f
-- title:
--   Flat Model: glue St of
-- statement:
--   The Flat Model construction uses the glue St of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GluingOfConnectedness.lean#L23-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GluingOfConnectedness.lean#L23-L33

import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_70.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitChartAt
import Definitions.hex_c8.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DensityStatementHoldsStatement
import Definitions.hex_7a.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictionStatementHoldsStatement
import Definitions.hex_28.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModularityOfDensityStatement
import Definitions.hex_f5.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalOfConnectedDensityStatement
import Definitions.hex_55.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GluingOfConnectedness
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

theorem GlobalTheory.FlatModel.glueSt_of (hC : ConnSt) (hZ : GlobalTheory.IndefiniteRowSideFullHecke.SpecialFibreUnits.PropZ) : GlueSt := by sorry
