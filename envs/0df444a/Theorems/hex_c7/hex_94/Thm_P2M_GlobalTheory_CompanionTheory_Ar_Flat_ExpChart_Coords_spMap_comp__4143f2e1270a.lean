-- Prove2me | Theorems.hex_c7.hex_94.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Flat_ExpChart_Coords_spMap_comp__4143f2e1270a
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_Flat_ExpChart_Coords_spMap_comp__4143f2e1270a
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:09:44.582802+00:00
-- url     : https://prove2.me/theorems/c7947764-439f-4aa4-bff1-19dcc1d25bc4
-- title:
--   P2 M Global Theory Companion Theory Ar Flat Exp Chart Coords sp Map comp  4143f2e1270a: P2 M Global Theory Companion Theory Ar Flat Exp Chart Coords sp Map comp  4143f2e1270a
-- statement:
--   The P2 M Global Theory Companion Theory Ar Flat Exp Chart Coords sp Map comp  4143f2e1270a construction uses the P2 M Global Theory Companion Theory Ar Flat Exp Chart Coords sp Map comp  4143f2e1270a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsExpChartStandardSmooth.lean#L48-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsExpChartStandardSmooth.lean#L48-L50

import Mathlib
import Definitions.hex_a7.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_OneLeftSpMap
import Definitions.hex_99.hex_82.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AppLEBasicOpenIsStandardSmooth
import Definitions.hex_60.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsDualElements
import Definitions.hex_cf.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DerivationVanishingConstants
import Definitions.hex_6d.hex_30.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsExpChartStandardSmooth
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ExpChart GlobalTheory.CompanionTheory.Ar.Flat.ExpChart.Coords
open GlobalTheory.HolHom GlobalTheory.CompanionTheory.Ar.Flat.ExpChart
variable {R C D : Type} [CommRing R] [CommRing C] [CommRing D]

theorem P2M_GlobalTheory_CompanionTheory_Ar_Flat_ExpChart_Coords_spMap_comp__4143f2e1270a (β : R →+* C) (κ : C →+* D) : spMap (κ.comp β) = spMap κ ≫ spMap β := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«Flat».«ExpChart».«Coords».«spMap_comp'» := P2M_GlobalTheory_CompanionTheory_Ar_Flat_ExpChart_Coords_spMap_comp__4143f2e1270a
