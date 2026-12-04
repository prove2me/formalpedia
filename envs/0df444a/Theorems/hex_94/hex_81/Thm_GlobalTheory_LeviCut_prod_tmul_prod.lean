-- Prove2me | Theorems.hex_94.hex_81.Thm_GlobalTheory_LeviCut_prod_tmul_prod
-- name    : GlobalTheory.LeviCut.prod_tmul_prod
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T03:29:52.461167+00:00
-- url     : https://prove2.me/theorems/9481e52e-efac-5d38-9fbd-056d4a913962
-- title:
--   Levi Cut: prod tmul prod
-- statement:
--   The Levi Cut construction uses the prod tmul prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualWeylHighestWeightRestrictionBlockDiagonal.lean#L102-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualWeylHighestWeightRestrictionBlockDiagonal.lean#L102-L109

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_bf.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylHighestWeightRestrictionBlockDiagonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LeviCut

theorem GlobalTheory.LeviCut.prod_tmul_prod {ι A B : Type} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
    (s : Finset ι) (a : ι → A) (b : ι → B) :
    ∏ i ∈ s, (a i ⊗ₜ[ℚ] b i) = (∏ i ∈ s, a i) ⊗ₜ[ℚ] (∏ i ∈ s, b i) := by sorry
