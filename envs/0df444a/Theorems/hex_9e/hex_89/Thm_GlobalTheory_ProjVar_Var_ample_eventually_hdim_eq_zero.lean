-- Prove2me | Theorems.hex_9e.hex_89.Thm_GlobalTheory_ProjVar_Var_ample_eventually_hdim_eq_zero
-- name    : GlobalTheory.ProjVar.Var.ample.eventually_hdim_eq_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:04:04.199986+00:00
-- url     : https://prove2.me/theorems/9e89724a-ae23-5038-a176-93fdf99c1a33
-- title:
--   ample: eventually hdim eq zero
-- statement:
--   The ample construction uses the eventually hdim eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/FinrankRiemannRochNsmulHyperplane.lean#L437-L444
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/FinrankRiemannRochNsmulHyperplane.lean#L437-L444

import Mathlib
import Definitions.hex_73.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRiemannRochSpaceIffRegularAtEverywhere
import Definitions.hex_47.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotHasNonzeroSecOfIsEmpty
import Definitions.hex_12.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankRiemannRochNsmulHyperplane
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.CechPic GlobalTheory.Adelic GlobalTheory.Cartier GlobalTheory.Cartier.CartierDiv GlobalTheory.QCoh
open GlobalTheory GlobalTheory.ProjVar
open GlobalTheory.ProjVar.Var
variable {F : Type} [Field F] (Y : Var F)
variable {Y}
variable {Δ A B : Y.Dv} {L : LB Y.X}

theorem GlobalTheory.ProjVar.Var.ample.eventually_hdim_eq_zero (h : Y.ample A) (Δ : Y.Dv) :
    ∀ᶠ n : ℕ in atTop, ∀ i, 0 < i → Y.hdim i (Δ + n • A) = 0 := by sorry
