-- Prove2me | Theorems.hex_7d.hex_bd.Thm_GlobalTheory_T_key_degree_of_bad_reduction
-- name    : GlobalTheory.T.key_degree_of_bad_reduction
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:44:48.850971+00:00
-- url     : https://prove2.me/theorems/7dbd4ecf-a0ea-5031-872e-33951198ff57
-- title:
--   T: key degree of bad reduction
-- statement:
--   The T construction uses the key degree of bad reduction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/KeyDegreeOfBadReductionStatement.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/KeyDegreeOfBadReductionStatement.lean#L13-L14

import Mathlib
import Definitions.hex_69.hex_13.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_KeyDegreeOfBadReduction
import Definitions.hex_1d.hex_f5.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_KeyBadSt
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_34.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_KeyDegreeOfBadReductionStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.key_degree_of_bad_reduction : KeyBadSt → KeyDegSt := by sorry
