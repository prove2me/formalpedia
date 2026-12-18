-- Prove2me | Theorems.hex_79.hex_0b.Thm_GlobalTheory_CompanionTheory_Ar_Sl_slopeBound_and_lemmaS_of_siegel
-- name    : GlobalTheory.CompanionTheory.Ar.Sl.slopeBound_and_lemmaS_of_siegel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T19:21:04.902488+00:00
-- url     : https://prove2.me/theorems/790bea0b-911d-51e9-adcb-710060144b9c
-- title:
--   Sl: slope Bound and lemma S of siegel
-- statement:
--   The Sl construction uses the slope Bound and lemma S of siegel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SlopeBoundOfLineLargeDegree.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SlopeBoundOfLineLargeDegree.lean#L17-L19

import Mathlib
import Definitions.hex_1d.hex_f5.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_KeyBadSt
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_8b.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SlopeBoundOfLargeDegreeLineStatement
import Definitions.hex_34.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_KeyDegreeOfBadReductionStatement
import Definitions.hex_13.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_KeyBadReductionHoldsStatement
import Definitions.hex_80.hex_07.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SlopeBoundOfLineLargeDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl

theorem GlobalTheory.CompanionTheory.Ar.Sl.slopeBound_and_lemmaS_of_siegel :
    LineOfLargeDegree.Statement → SlopeBoundSt ∧ Prov.LemmaS := by sorry
