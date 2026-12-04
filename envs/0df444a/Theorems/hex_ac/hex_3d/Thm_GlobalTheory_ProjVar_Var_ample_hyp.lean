-- Prove2me | Theorems.hex_ac.hex_3d.Thm_GlobalTheory_ProjVar_Var_ample_hyp
-- name    : GlobalTheory.ProjVar.Var.ample_hyp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:03:45.177694+00:00
-- url     : https://prove2.me/theorems/ac3d8c51-1c39-553c-81ea-cd14dfef6989
-- title:
--   Var: ample hyp
-- statement:
--   The Var construction uses the ample hyp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/FinrankRiemannRochNsmulHyperplane.lean#L448-L450
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/FinrankRiemannRochNsmulHyperplane.lean#L448-L450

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
variable (Y)

theorem GlobalTheory.ProjVar.Var.ample_hyp {i : Fin (Y.N + 1)} (hi : Y.ι (genericPoint Y.X) ∈ ProjSpace.chart F Y.N i) :
    Y.ample (Y.hyp hi) := by sorry
