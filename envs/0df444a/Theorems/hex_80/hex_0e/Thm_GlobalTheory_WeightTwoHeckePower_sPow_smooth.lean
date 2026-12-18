-- Prove2me | Theorems.hex_80.hex_0e.Thm_GlobalTheory_WeightTwoHeckePower_sPow_smooth
-- name    : GlobalTheory.WeightTwoHeckePower.sPow_smooth
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T07:24:25.025269+00:00
-- url     : https://prove2.me/theorems/800e5812-1d94-5941-b4c5-dfc0fdc51621
-- title:
--   Weight Two Hecke Power: s Pow smooth
-- statement:
--   The Weight Two Hecke Power construction uses the s Pow smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SPowSmooth.lean#L10-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SPowSmooth.lean#L10-L16

import Mathlib
import Definitions.hex_a8.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckePowOne
import Definitions.hex_12.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GenericModelComplexSmooth
import Definitions.hex_cd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmoothOfRelativeDimensionFibrePower
import Definitions.hex_00.hex_88.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SPowSmooth
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.WeightTwoHeckePower
open GlobalTheory GlobalTheory.WeightTwoHeckePower

theorem GlobalTheory.WeightTwoHeckePower.sPow_smooth : ∀ (G : GDatum) (gb : GBase G ℂ) (N : ℕ), 3 ≤ N → ∀ (X : GenModel gb N) (r : ℕ),
    ∃ d : ℕ, SmoothOfRelativeDimension d (sPow X r) := by sorry
