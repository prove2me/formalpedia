-- Prove2me | Theorems.hex_ba.hex_80.Thm_GlobalTheory_UPel_GeometricLevelExistence_unitOn_pull_spMap
-- name    : GlobalTheory.UPel.GeometricLevelExistence.unitOn_pull_spMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:38:26.780828+00:00
-- url     : https://prove2.me/theorems/ba80cf8a-1fa0-55ca-a04f-c2239a1e76c4
-- title:
--   Geometric Level Existence: unit On pull sp Map
-- statement:
--   The Geometric Level Existence construction uses the unit On pull sp Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLevelGeometricFibre.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLevelGeometricFibre.lean#L22-L25

import Mathlib
import Definitions.hex_4e.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDefiniteDatumGoodObj
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_4c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorModuliWithSymplecticLevelRepresentab
import Definitions.hex_3d.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveLevelFamily
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_3e.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelGeometricFibre
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.GeometricLevelExistence
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor

theorem GlobalTheory.UPel.GeometricLevelExistence.unitOn_pull_spMap {K Ω : Type} [CommRing K] [CommRing Ω] (i : K →+* Ω) (c : Kˣ) :
    Units.map (spMap i).appTop.hom.toMonoidHom (unitOn c) = unitOn (Units.map i.toMonoidHom c) := by sorry
