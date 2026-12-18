-- Prove2me | Theorems.hex_6e.hex_01.Thm_GlobalTheory_T_flag_model_exists_of_given
-- name    : GlobalTheory.T.flag_model_exists_of_given
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:00:22.70935+00:00
-- url     : https://prove2.me/theorems/6e018f55-b6ac-5002-a178-79e2f632bf1b
-- title:
--   T: flag model exists of given
-- statement:
--   The T construction uses the flag model exists of given property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagModelExistsOfGivenStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagModelExistsOfGivenStatement.lean#L9-L10

import Mathlib
import Definitions.hex_74.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelExistsOfGiven
import Mathlib
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_5d.hex_21.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_ExistsFlagModelBaseMetric
import Definitions.hex_e9.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_RootOnFund
import Definitions.hex_e6.hex_31.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelExistsOfGivenStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.flag_model_exists_of_given : Given → PB.FlagModelExists := by sorry
