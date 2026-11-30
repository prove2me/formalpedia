-- Prove2me | Theorems.hex_5a.hex_fe.Thm_GlobalTheory_CompanionTheory_Ar_HT_ModelTest_isCp_exists
-- name    : GlobalTheory.CompanionTheory.Ar.HT.ModelTest.isCp_exists
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:20:32.179447+00:00
-- url     : https://prove2.me/theorems/5afeedc4-8cd6-4ab4-882b-12a691d1485f
-- title:
--   Model Test: is Cp exists
-- statement:
--   The Model Test construction uses the is Cp exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/OverZpOfInFibre.lean#L16-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/OverZpOfInFibre.lean#L16-L24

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

theorem GlobalTheory.CompanionTheory.Ar.HT.ModelTest.isCp_exists (p : ℕ) (hp : p ≠ 0) : ∃ κ : ℂ, IsCp p κ := by sorry
