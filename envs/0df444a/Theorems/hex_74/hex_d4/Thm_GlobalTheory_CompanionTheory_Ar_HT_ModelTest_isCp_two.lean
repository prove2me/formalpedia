-- Prove2me | Theorems.hex_74.hex_d4.Thm_GlobalTheory_CompanionTheory_Ar_HT_ModelTest_isCp_two
-- name    : GlobalTheory.CompanionTheory.Ar.HT.ModelTest.isCp_two
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:20:03.166131+00:00
-- url     : https://prove2.me/theorems/74d4dc66-4e6b-55a6-8ca6-27c5951dbf43
-- title:
--   Model Test: is Cp two
-- statement:
--   The Model Test construction uses the is Cp two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/OverZpOfInFibre.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/OverZpOfInFibre.lean#L12-L14

import Mathlib
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_4d.hex_6e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverZpOfInFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT GlobalTheory.CompanionTheory.Ar.HT.ModelTest
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles

theorem GlobalTheory.CompanionTheory.Ar.HT.ModelTest.isCp_two : IsCp 2 (4 : ℚ) := by sorry
