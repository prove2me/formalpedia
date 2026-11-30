-- Prove2me | Theorems.hex_5a.hex_3d.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_symm_last_two
-- name    : ReciprocityTheory.ChartRestriction.G.AI.I1.symm_last_two
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:10:41.110062+00:00
-- url     : https://prove2.me/theorems/5a3d9a2e-68eb-5f51-a323-be12376ed859
-- title:
--   I1: symm last two
-- statement:
--   The I1 construction uses the symm last two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArithmeticIntersection/MultihomogeneousIdeals/MultiIsProjVarFOfRatDiv.lean#L90-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArithmeticIntersection/MultihomogeneousIdeals/MultiIsProjVarFOfRatDiv.lean#L90-L154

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

theorem ReciprocityTheory.ChartRestriction.G.AI.I1.symm_last_two {I : IFamily F ι} (hI : IsFieldIntersection I) {V : Ideal (MRingOver F ι)}
    {n : ℕ} (hV : IsProjVarF V (n + 2)) (L : Fin n → K → ℤ) (a b : K → ℤ) :
    I V (n + 2) (Fin.snoc (α := fun _ => K → ℤ) (Fin.snoc (α := fun _ => K → ℤ) L a) b) =
      I V (n + 2) (Fin.snoc (α := fun _ => K → ℤ) (Fin.snoc (α := fun _ => K → ℤ) L b) a) := by sorry
