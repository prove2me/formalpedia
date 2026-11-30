-- Prove2me | Theorems.hex_9a.hex_1f.Thm_GlobalTheory_det_mul_conj_eq_one_of_preserves
-- name    : GlobalTheory.det_mul_conj_eq_one_of_preserves
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:33:20.608328+00:00
-- url     : https://prove2.me/theorems/9a1f6755-ce74-5ee4-804f-d367ec627cb6
-- title:
--   Global Theory: det mul conj eq one of preserves
-- statement:
--   The Global Theory construction uses the det mul conj eq one of preserves property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RelativeDeterminantIsometryNormOne.lean#L7-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RelativeDeterminantIsometryNormOne.lean#L7-L27

import Mathlib
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_c8.hex_94.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelativeDeterminantIsometryNormOne
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions Formalism.L2.Ker
open GlobalTheory

theorem GlobalTheory.det_mul_conj_eq_one_of_preserves {K E : Type} [Field K] [Field E] [Algebra K E] (cj : E →+* E)
    {n : Type} [Fintype n] [DecidableEq n] (φ : (n → K) →ₗ[K] (n → K))
    (h : ∀ v u : n → K, ∑ w, algebraMap K E (φ v w) * cj (algebraMap K E (φ u w))
      = ∑ w, algebraMap K E (v w) * cj (algebraMap K E (u w))) :
    algebraMap K E (LinearMap.det φ) * cj (algebraMap K E (LinearMap.det φ)) = 1 := by sorry
