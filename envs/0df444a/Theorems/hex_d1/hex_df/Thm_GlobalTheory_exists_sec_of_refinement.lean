-- Prove2me | Theorems.hex_d1.hex_df.Thm_GlobalTheory_exists_sec_of_refinement
-- name    : GlobalTheory.exists_sec_of_refinement
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:37:08.263448+00:00
-- url     : https://prove2.me/theorems/d1df296b-79c9-48b5-b9d2-b846550e712e
-- title:
--   Global Theory: exists sec of refinement
-- statement:
--   The Global Theory construction uses the exists sec of refinement property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/ExistsSecNonzeroLocusEqBasicOpen.lean#L15-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/ExistsSecNonzeroLocusEqBasicOpen.lean#L15-L40

import Mathlib
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_f9.hex_91.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqBasicOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open LBGerm
variable {X : Scheme.{0}}

theorem GlobalTheory.exists_sec_of_refinement {M : LB X} (hM : M.IsLB) {α : Type} (W : α → X.Opens) (i : α → M.ι)
    (hW : ∀ a, W a ≤ M.U (i a)) (hc : ∀ y : X, ∃ a, y ∈ W a) (t : ∀ a, Γ(X, W a))
    (ht : ∀ (y : X) a b, y ∈ W a → y ∈ W b → gs (𝟙 X) y _ (t a) =
      (gm (𝟙 X) y (M.U (i a) ⊓ M.U (i b)) (M.g (i a) (i b))).val * gs (𝟙 X) y _ (t b)) :
    ∃ u : M.Sec, ∀ (y : X) k a, y ∈ M.U k → y ∈ W a → gs (𝟙 X) y _ (u.f k) =
      (gm (𝟙 X) y (M.U k ⊓ M.U (i a)) (M.g k (i a))).val * gs (𝟙 X) y _ (t a) := by sorry
