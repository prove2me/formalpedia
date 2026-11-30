-- Prove2me | Theorems.hex_4c.hex_95.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_multi_swap_last_two
-- name    : ReciprocityTheory.ChartRestriction.G.AI.I1.multi_swap_last_two
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:10:34.902135+00:00
-- url     : https://prove2.me/theorems/4c95122f-a15d-568d-9ce7-fa1c4e0035ca
-- title:
--   I1: multi swap last two
-- statement:
--   The I1 construction uses the multi swap last two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArithmeticIntersection/MultihomogeneousIdeals/MultiIsProjVarFOfRatDiv.lean#L156-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArithmeticIntersection/MultihomogeneousIdeals/MultiIsProjVarFOfRatDiv.lean#L156-L180

import Definitions.hex_73.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_Exists
import Definitions.hex_cb.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MultiIsProjVarFOfRatDiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)] {F : Type*} [Field F]

theorem ReciprocityTheory.ChartRestriction.G.AI.I1.multi_swap_last_two {I : IFamily F ι} (hI : IsFieldIntersection I)
    {V : Ideal (MRingOver F ι)} {m : ℕ} (hV : IsProjVarF V (m + 1 + 1))
    (L : Fin (m + 1 + 1) → K → ℤ) :
    I V (m + 1 + 1) (L ∘ Equiv.swap (Fin.last m).castSucc (Fin.last (m + 1))) =
      I V (m + 1 + 1) L := by sorry
