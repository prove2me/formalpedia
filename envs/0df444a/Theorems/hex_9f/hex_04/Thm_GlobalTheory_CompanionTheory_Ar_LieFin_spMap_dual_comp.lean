-- Prove2me | Theorems.hex_9f.hex_04.Thm_GlobalTheory_CompanionTheory_Ar_LieFin_spMap_dual_comp
-- name    : GlobalTheory.CompanionTheory.Ar.LieFin.spMap_dual_comp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:01:10.082917+00:00
-- url     : https://prove2.me/theorems/9f046d3a-025e-4d6a-81da-706125774a4b
-- title:
--   Lie Fin: sp Map dual comp
-- statement:
--   The Lie Fin construction uses the sp Map dual comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LieModelFiniteProjectiveBis.lean#L20-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LieModelFiniteProjectiveBis.lean#L20-L25

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_8d.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLie
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_7c.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieChart
import Definitions.hex_22.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueSemilinearStatement
import Definitions.hex_62.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalizationSheafGlueModulesStatement
import Definitions.hex_f9.hex_40.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProjectiveModulesGlueCoverStatement
import Definitions.hex_ce.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalizedModuleBaseChangeStatement
import Definitions.hex_4e.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualModuleFiniteProjectiveStatement
import Definitions.hex_ff.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualNumberPointsGlueStatement
import Definitions.hex_86.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteProjectiveBis
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieFin

theorem GlobalTheory.CompanionTheory.Ar.LieFin.spMap_dual_comp {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (c : A →+* B) (d : B →+* C) :
    spMap (dualMap d) ≫ spMap (dualMap c) = spMap (dualMap (d.comp c)) := by sorry
