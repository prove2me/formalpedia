-- Prove2me | Theorems.hex_54.hex_c9.Thm_GlobalTheory_CovTest_gdegPull
-- name    : GlobalTheory.CovTest.gdegPull
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:37:19.134548+00:00
-- url     : https://prove2.me/theorems/54c9f1d7-066a-5921-9dec-2ddfacd3f8b7
-- title:
--   Cov Test: gdeg Pull
-- statement:
--   The Cov Test construction uses the gdeg Pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericDegreePullbackFormula.lean#L65-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericDegreePullbackFormula.lean#L65-L76

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_d4.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfSwap2
import Definitions.hex_b8.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernPartOverProperClosedEqZeroStatement
import Definitions.hex_fe.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenEtaleChartCoveringComplexPointsStatement
import Definitions.hex_76.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernDensityPullbackWeightInLiftedChartStatement
import Definitions.hex_b0.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernPartPreimageOfFiniteLiftedChartCoveringStatement
import Definitions.hex_9a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericDegreePullbackFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
open MeasureTheory GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.Points
open scoped ENNReal
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CovTest

theorem GlobalTheory.CovTest.gdegPull : GdegPull := by sorry
