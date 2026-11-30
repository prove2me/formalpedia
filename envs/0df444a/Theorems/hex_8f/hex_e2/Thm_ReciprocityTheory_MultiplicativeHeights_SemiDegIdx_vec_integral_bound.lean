-- Prove2me | Theorems.hex_8f.hex_e2.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_vec_integral_bound
-- name    : ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.vec_integral_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T11:01:56.717587+00:00
-- url     : https://prove2.me/theorems/8fe275a8-b149-4596-8a5a-58b6683e2b71
-- title:
--   Semi Deg Idx: vec integral bound
-- statement:
--   The Semi Deg Idx construction uses the vec integral bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/SemiDegCE.lean#L90-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/SemiDegCE.lean#L90-L108

import Definitions.hex_37.hex_05.Def_ReciprocityTheory_SemistableReduction_SemiDegCD
import Definitions.hex_51.hex_55.Def_ReciprocityTheory_SemistableReduction_SemiDegCE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.MultiplicativeHeights ReciprocityTheory.MultiplicativeHeights.SemiDegIdx
open NumberField Matrix
open scoped nonZeroDivisors Pointwise

theorem ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.vec_integral_bound {K : Type} [Field K] [NumberField K] {k : ℕ} (S : HermForm K k)
    (X : Submodule (𝓞 K) (Fin k → K)) (hfg : X.FG) (hstd : intVec K k ≤ X)
    (hint : IsIntegralOn S X) (hG : S.G.det ≠ 0) :
    (vecIdx X : ℚ) ^ 2 ≤ |Algebra.norm ℚ S.G.det| := by sorry
