-- Prove2me | Theorems.hex_cf.hex_e5.Thm_ReciprocityTheory_AnForm_A_PlurisubharmonicExtension_trunc_bdd
-- name    : ReciprocityTheory.AnForm.A.PlurisubharmonicExtension.trunc_bdd
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T00:36:14.558617+00:00
-- url     : https://prove2.me/theorems/cfe5e9c6-b9d4-4f36-9ee9-bff75b952618
-- title:
--   Plurisubharmonic Extension: trunc bdd
-- statement:
--   The Plurisubharmonic Extension construction uses the trunc bdd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/PlurisubharmonicFunctions/PshExt.lean#L69-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/PlurisubharmonicFunctions/PshExt.lean#L69-L75

import Definitions.hex_f7.hex_db.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExtB
import Definitions.hex_9e.hex_60.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Metric Real Filter Topology MeasureTheory
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.A ReciprocityTheory.AnForm.A.PlurisubharmonicExtension
open ReciprocityTheory.AnForm.A
variable {D : ℕ} {U : Set (Fin D → ℂ)} {S : Finset (Fin D)} {u : (Fin D → ℂ) → ℝ} {C κ : ℝ}
variable (hU : IsOpen U) (hU1 : U ⊆ ball 0 1) (hc : ContinuousOn u (U \ coordDiv S))
    (hpsh : IsPsh (U \ coordDiv S) u)
    (hg : ∀ z ∈ U \ coordDiv S, u z ≤ C * log (exp 1 + ∑ i ∈ S, log ‖z i‖⁻¹))
include hU hU1 hc hpsh hg

theorem ReciprocityTheory.AnForm.A.PlurisubharmonicExtension.trunc_bdd {z : Fin D → ℂ} (hz : z ∈ U) :
    IsBoundedUnder (· ≤ ·) (𝓝[U \ coordDiv S] z) (trunc u κ) := by sorry
