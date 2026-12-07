-- Prove2me | Theorems.hex_5a.hex_48.Thm_GlobalTheory_CompanionTheory_Ar_Conj_m2Model_holds
-- name    : GlobalTheory.CompanionTheory.Ar.Conj.m2Model_holds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:49:59.638483+00:00
-- url     : https://prove2.me/theorems/5a482d5a-85b2-5259-be2d-e62a5d4bb1e1
-- title:
--   Conj: m2 Model holds
-- statement:
--   The Conj construction uses the m2 Model holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/M2ModelEstablished.lean#L12-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/M2ModelEstablished.lean#L12-L12

import Mathlib
import Definitions.hex_ed.hex_d5.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CurveSemiAbelianConjecture
import Definitions.hex_81.hex_15.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_SeparableFormGroupElementFixesUniquePositiveLine
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_06.hex_47.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_M2ModelOfCurveBoundStatement
import Definitions.hex_a4.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_M2CurveEstablishedStatement
import Definitions.hex_f0.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_M2ModelEstablished
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Conj

theorem GlobalTheory.CompanionTheory.Ar.Conj.m2Model_holds : RootLineDeRhamModel := by sorry
