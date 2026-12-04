-- Prove2me | Theorems.hex_6f.hex_be.Thm_GlobalTheory_CompanionTheory_Hodge_Nerve_nerveCx_shortExact
-- name    : GlobalTheory.CompanionTheory.Hodge.Nerve.nerveCx_shortExact
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T04:07:18.082574+00:00
-- url     : https://prove2.me/theorems/6fbe3f31-e1a3-58a6-b6a2-009de27ca01c
-- title:
--   Nerve: nerve Cx short Exact
-- statement:
--   The Nerve construction uses the nerve Cx short Exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsToCoindShortExact.lean#L22-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsToCoindShortExact.lean#L22-L41

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_95.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfIsAffineOpen
import Definitions.hex_e1.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_TopologicalKrullDimLeOfIrreducibleCloseds
import Definitions.hex_d3.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CubeResApply
import Definitions.hex_a3.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NaturalDegreeZeroHomologyIsoStatement
import Definitions.hex_05.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoinducedNerveAcyclicStatement
import Definitions.hex_d4.hex_32.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoinducedCechAcyclicStatement
import Definitions.hex_31.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NerveCechDegreeZeroCompatibleStatement
import Definitions.hex_3d.hex_22.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CochainCohomologyNerveHomologyEquivStatement
import Definitions.hex_bd.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechStructureSheafComparisonStatement
import Definitions.hex_02.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsToCoindShortExact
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
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj Limits
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hodge GlobalTheory.CompanionTheory.Hodge.Nerve

theorem GlobalTheory.CompanionTheory.Hodge.Nerve.nerveCx_shortExact {R : Type} [CommRing R] {C : Type} [Category.{0} C]
    (S : ShortComplex (C ⥤ ModuleCat.{0} R))
    (hS : ∀ a : C, (S.map ((evaluation _ _).obj a)).ShortExact) : (S.map nerveCx).ShortExact := by sorry
