-- Prove2me | Theorems.hex_85.hex_4a.Thm_GlobalTheory_FlatModel_modSt_of_densSt
-- name    : GlobalTheory.FlatModel.modSt_of_densSt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:41:46.652896+00:00
-- url     : https://prove2.me/theorems/854acb78-2ca6-55cc-9781-a1ae7f3c047c
-- title:
--   Flat Model: mod St of dens St
-- statement:
--   The Flat Model construction uses the mod St of dens St property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModularityOfDensity.lean#L44-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModularityOfDensity.lean#L44-L105

import Mathlib
import Definitions.hex_70.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitChartAt
import Definitions.hex_66.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsModelWithRatio
import Definitions.hex_b7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlowupNormalizationCartierStatement
import Definitions.hex_e0.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TestPointLiftProperStatement
import Definitions.hex_11.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricallyIrreduciblePullbackIsoStatement
import Definitions.hex_e1.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitChartAtInvertiblePStatement
import Definitions.hex_ce.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OpenImmersionRingFactorStatement
import Definitions.hex_a1.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizationUnitsChartsStatement
import Definitions.hex_ed.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModularityOfDensity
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
open Modif

theorem GlobalTheory.FlatModel.modSt_of_densSt : DensSt → ModSt := by sorry
