-- Prove2me | Theorems.hex_77.hex_97.Thm_ReciprocityTheory_MultiplicativeHeights_SemiPt_sum_log_norm_emb
-- name    : ReciprocityTheory.MultiplicativeHeights.SemiPt.sum_log_norm_emb
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T15:05:55.933051+00:00
-- url     : https://prove2.me/theorems/779715b3-95fe-49b1-bbea-fb6d129de232
-- title:
--   Semi Pt: sum log norm emb
-- statement:
--   The Semi Pt construction uses the sum log norm emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/SemiDegE.lean#L176-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/SemiDegE.lean#L176-L194

import Definitions.hex_cb.hex_a3.Def_ReciprocityTheory_SemistableReduction_SemiDegSt
import Definitions.hex_f8.hex_a5.Def_ReciprocityTheory_SemistableReduction_SemiDegE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.MultiplicativeHeights ReciprocityTheory.MultiplicativeHeights.SemiPt
open Matrix NumberField ComplexConjugate
open scoped ComplexOrder

theorem ReciprocityTheory.MultiplicativeHeights.SemiPt.sum_log_norm_emb {K : Type} [Field K] [NumberField K] (a : K) :
    ∑ σ : K →+* ℂ, Real.log ‖σ a‖ = Real.log |((Algebra.norm ℚ a : ℚ) : ℝ)| := by sorry
