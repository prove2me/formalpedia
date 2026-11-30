-- Prove2me | Theorems.hex_ba.hex_2f.Thm_ReciprocityTheory_AnForm_M_det_fderiv_transition_ne_zero
-- name    : ReciprocityTheory.AnForm.M.det_fderiv_transition_ne_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:44:40.975919+00:00
-- url     : https://prove2.me/theorems/ba2f48a3-1374-5e69-acf9-5c021eb2375a
-- title:
--   M: det fderiv transition ne zero
-- statement:
--   The M construction uses the det fderiv transition ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/PotentialTheory/DegreeInhab.lean#L20-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/PotentialTheory/DegreeInhab.lean#L20-L51

import Definitions.hex_8d.hex_a6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialPullbackStatement
import Definitions.hex_7d.hex_bb.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeInhab
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open FinHolAtlas
variable {e : ℕ} {X : Type} [TopologicalSpace X]

theorem ReciprocityTheory.AnForm.M.det_fderiv_transition_ne_zero (A : FinHolAtlas e X) (j k : Fin A.n)
    {y : Fin e → ℂ} (hy : y ∈ (A.chart j).target) (hk : (A.chart j).symm y ∈ (A.chart k).source) :
    LinearMap.det (fderiv ℂ (A.chart k ∘ (A.chart j).symm) y :
      (Fin e → ℂ) →ₗ[ℂ] (Fin e → ℂ)) ≠ 0 := by sorry
