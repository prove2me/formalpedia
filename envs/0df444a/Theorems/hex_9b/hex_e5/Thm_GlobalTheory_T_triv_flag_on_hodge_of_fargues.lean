-- Prove2me | Theorems.hex_9b.hex_e5.Thm_GlobalTheory_T_triv_flag_on_hodge_of_fargues
-- name    : GlobalTheory.T.triv_flag_on_hodge_of_fargues
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:45:06.32969+00:00
-- url     : https://prove2.me/theorems/9be5b646-ac83-529e-afa3-f5a97a98c22c
-- title:
--   T: triv flag on hodge of fargues
-- statement:
--   The T construction uses the triv flag on hodge of fargues property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TrivFlagOnHodgeOfFarguesStatement.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TrivFlagOnHodgeOfFarguesStatement.lean#L18-L19

import Mathlib
import Definitions.hex_94.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TrivFlagOnHodgeOfFargues
import Definitions.hex_2e.hex_4d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsPreFamilyOfLatticeFamilyTwo
import Definitions.hex_69.hex_e3.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HodgeLatticeFlagBound
import Definitions.hex_c4.hex_d4.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_TrivFlagOnHodge
import Definitions.hex_4a.hex_9d.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HodgeLatticeFlagBoundAllPlaces
import Definitions.hex_17.hex_75.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_HodgeTateNormComparison
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_54.hex_23.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Algebra__QuotientByFiniteFlatStatement_f78b19e861f50157
import Definitions.hex_77.hex_b8.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Algebra__ZarhinStatement_5859ff56c184faee
import Definitions.hex_52.hex_a3.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_HodgeTateDatumStatement
import Definitions.hex_65.hex_aa.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_OrdinaryCurveStatement
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_98.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TrivFlagOnHodgeOfFarguesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.triv_flag_on_hodge_of_fargues : GlobalTheory.CompanionTheory.Ar.HT.FarguesHodgeTate → TrivFlagOnHodge := by sorry
