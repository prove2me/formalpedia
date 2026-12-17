-- Prove2me | Theorems.hex_92.hex_e1.Thm_GlobalTheory_GenFan_genFanSt_of_toroidalCharts
-- name    : GlobalTheory.GenFan.genFanSt_of_toroidalCharts
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:33:43.360691+00:00
-- url     : https://prove2.me/theorems/92e121dd-be63-53be-a44a-0a3b7b9ee45d
-- title:
--   Gen Fan: gen Fan St of toroidal Charts
-- statement:
--   The Gen Fan construction uses the gen Fan St of toroidal Charts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GenericFanOfToroidalCharts.lean#L18-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GenericFanOfToroidalCharts.lean#L18-L27

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_b6.hex_71.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ToroidalChartsForFan_6a43ab9cb065e27d
import Definitions.hex_c2.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasConesIff
import Definitions.hex_9b.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConeAtOfToricChartStatement
import Definitions.hex_f3.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConeAtInteriorPointStatement
import Definitions.hex_2c.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToricChartsGlobalConditionsStatement
import Definitions.hex_81.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToricChartsPolarizedModelStatement
import Definitions.hex_c8.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GenericFanOfToroidalCharts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
open GlobalTheory GlobalTheory.GenFan

theorem GlobalTheory.GenFan.genFanSt_of_toroidalCharts (hP : GlobalTheory.Published.ToroidalChartsForFan) : GenFanSt := by sorry
