-- Prove2me | Theorems.hex_50.hex_a4.Thm_GlobalTheory_CompanionTheory_Hodge_vanSt
-- name    : GlobalTheory.CompanionTheory.Hodge.vanSt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:36:31.846557+00:00
-- url     : https://prove2.me/theorems/50a45b78-8f40-50eb-be83-a041fc18bfd5
-- title:
--   Hodge: van St
-- statement:
--   The Hodge construction uses the van St property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TopologicalKrullDimLeOfSmooth.lean#L42-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TopologicalKrullDimLeOfSmooth.lean#L42-L51

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_ef.hex_6a.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_AbelianSchemeSpreadsOverLocalization
import Definitions.hex_9a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteLengthOfIsArtinianRingAnnihilator
import Definitions.hex_40.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KrullDimSmoothSurjectiveTotal
import Definitions.hex_ca.hex_02.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_RegularCurve
import Definitions.hex_0f.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TopologicalKrullDimLeOfSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
set_option autoImplicit false
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hodge

theorem GlobalTheory.CompanionTheory.Hodge.vanSt (hCx : CxSt) (hCmp : CmpSt) : VanSt := by sorry
