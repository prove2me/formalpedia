-- Prove2me | Theorems.hex_92.hex_66.Thm_GlobalTheory_ProjVar_Var_inter_update_add
-- name    : GlobalTheory.ProjVar.Var.inter_update_add
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:03:52.138055+00:00
-- url     : https://prove2.me/theorems/9266310f-c546-537a-b29a-b52917d0dcec
-- title:
--   Var: inter update add
-- statement:
--   The Var construction uses the inter update add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/FinrankRiemannRochNsmulHyperplane.lean#L151-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/FinrankRiemannRochNsmulHyperplane.lean#L151-L154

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

theorem GlobalTheory.ProjVar.Var.inter_update_add (Δ : Fin Y.dim → Y.Dv) (i : Fin Y.dim) (A B : Y.Dv) :
    Y.inter (Function.update Δ i (A + B)) =
      Y.inter (Function.update Δ i A) + Y.inter (Function.update Δ i B) := by sorry
