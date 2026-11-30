-- Prove2me | Theorems.hex_5a.hex_a4.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_multi_eval_sec
-- name    : ReciprocityTheory.ChartRestriction.G.AI.I1.multi_eval_sec
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:10:44.805147+00:00
-- url     : https://prove2.me/theorems/5aa42d74-a860-5ffa-9583-19c391977a06
-- title:
--   I1: multi eval sec
-- statement:
--   The I1 construction uses the multi eval sec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArithmeticIntersection/MultihomogeneousIdeals/MultiIsProjVarFOfRatDiv.lean#L43-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArithmeticIntersection/MultihomogeneousIdeals/MultiIsProjVarFOfRatDiv.lean#L43-L50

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

theorem ReciprocityTheory.ChartRestriction.G.AI.I1.multi_eval_sec {I : IFamily F ι} (hI : IsFieldIntersection I) {V : Ideal (MRingOver F ι)}
    {n : ℕ} (hV : IsProjVarF V (n + 1)) (L : Fin (n + 1) → K → ℤ) :
    I V (n + 1) L = cycEval (fun W => I W n (Fin.init L))
      (ratDiv V (secNum F ι V (L (Fin.last n))) (secDen F ι V (L (Fin.last n)))) := by sorry
