-- Prove2me | Theorems.hex_c5.hex_0f.Thm_GlobalTheory_CMNorm_invol
-- name    : GlobalTheory.CMNorm.invol
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:46:59.293263+00:00
-- url     : https://prove2.me/theorems/c50f7712-eefa-5d27-841f-8e0f6d078116
-- title:
--   CMNorm: invol
-- statement:
--   The CMNorm construction uses the invol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateLinearTensorModuleDecomposition.lean#L30-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateLinearTensorModuleDecomposition.lean#L30-L36

import Mathlib
import Definitions.hex_6e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateLinearTensorModuleDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CMNorm
open Matrix
variable {A R Λ : Type} [CommRing A] [CommRing R] [CommRing Λ] [Algebra A R]

theorem GlobalTheory.CMNorm.invol (ι : Λ →+* R) (hspan : Submodule.span A (Set.range ι) = ⊤) (c : Λ →+* Λ)
    (cR : R →ₐ[A] R) (hc : ∀ a, cR (ι a) = ι (c a)) (hcc : ∀ a, c (c a) = a) (r : R) :
    cR (cR r) = r := by sorry
