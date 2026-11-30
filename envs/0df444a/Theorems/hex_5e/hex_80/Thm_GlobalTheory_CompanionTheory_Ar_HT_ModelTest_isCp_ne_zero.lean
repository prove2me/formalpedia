-- Prove2me | Theorems.hex_5e.hex_80.Thm_GlobalTheory_CompanionTheory_Ar_HT_ModelTest_isCp_ne_zero
-- name    : GlobalTheory.CompanionTheory.Ar.HT.ModelTest.isCp_ne_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:20:03.720728+00:00
-- url     : https://prove2.me/theorems/5e80a48d-b444-52c6-8f2a-568d7c28b1dd
-- title:
--   Model Test: is Cp ne zero
-- statement:
--   The Model Test construction uses the is Cp ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/OverZpOfInFibre.lean#L26-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/OverZpOfInFibre.lean#L26-L32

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

theorem GlobalTheory.CompanionTheory.Ar.HT.ModelTest.isCp_ne_zero {Ω : Type} [Field Ω] [CharZero Ω] {p : ℕ} (hp : p.Prime) {κ : Ω} (h : IsCp p κ) : κ ≠ 0 := by sorry
