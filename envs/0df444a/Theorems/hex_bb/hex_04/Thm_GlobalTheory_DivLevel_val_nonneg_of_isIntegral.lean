-- Prove2me | Theorems.hex_bb.hex_04.Thm_GlobalTheory_DivLevel_val_nonneg_of_isIntegral
-- name    : GlobalTheory.DivLevel.val_nonneg_of_isIntegral
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:49:02.995741+00:00
-- url     : https://prove2.me/theorems/bb04ac8a-06ae-5eb2-9294-67c35d485236
-- title:
--   Div Level: val nonneg of is Integral
-- statement:
--   The Div Level construction uses the val nonneg of is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarmonicValueTranslateDivisorLevelIntegralChart.lean#L239-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarmonicValueTranslateDivisorLevelIntegralChart.lean#L239-L241

import Mathlib
import Definitions.hex_28.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HarmonicValueTranslateAny
import Definitions.hex_eb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormalizedPullbackConjugateTranslateEqTranslateL
import Definitions.hex_4a.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarmonicValueTranslateDivisorLevelIntegralChart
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.MainNotions.ModuliIntegralCharts.H1.BoxTuple Formalism.MainNotions.ModuliIntegralCharts.H1.BidegreeTwoJet GlobalTheory GlobalTheory.PowGerm GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
open GlobalTheory GlobalTheory.DivLevel
open GlobalTheory.ConjPull GlobalTheory.OneOrder GlobalTheory.AlphaForm

theorem GlobalTheory.DivLevel.val_nonneg_of_isIntegral {F : Type} [Field F] (v : AddValuation F (WithTop ℚ)) {x : F} (hx : IsIntegral ℤ x) :
    0 ≤ v x := by sorry
