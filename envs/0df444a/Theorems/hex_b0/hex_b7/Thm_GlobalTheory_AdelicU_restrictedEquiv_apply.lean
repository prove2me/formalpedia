-- Prove2me | Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
-- name    : GlobalTheory.AdelicU.restrictedEquiv_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:16:30.102845+00:00
-- url     : https://prove2.me/theorems/b0b7ff25-b332-5e59-a799-d7bc33d05bae
-- title:
--   Adelic U: restricted Equiv apply
-- statement:
--   The Adelic U construction uses the restricted Equiv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EventuallyAlgebraMapMemIntegers.lean#L221-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EventuallyAlgebraMapMemIntegers.lean#L221-L222

import Mathlib
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_57.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyAlgebraMapMemIntegers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU
open scoped TensorProduct Matrix RestrictedProduct
open NumberField IsDedekindDomain Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
variable (σ : E →ₐ[F] E) (J : Matrix (Fin n) (Fin n) E)
variable (L : Submodule (𝓞 E) (Fin n → E)) [Submodule.IsLattice E L]

theorem GlobalTheory.AdelicU.restrictedEquiv_apply (g : GFin σ J) (v : HeightOneSpectrum (𝓞 F)) :
    restrictedEquiv σ J L g v = projFinLoc σ J v g := by sorry

attribute [defeq] GlobalTheory.AdelicU.restrictedEquiv_apply
