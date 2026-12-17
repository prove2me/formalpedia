-- Prove2me | Theorems.hex_c4.hex_77.Thm_GlobalTheory_RingChain_FrobTr_isFrobLin_of_modIso
-- name    : GlobalTheory.RingChain.FrobTr.isFrobLin_of_modIso
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:08:09.178387+00:00
-- url     : https://prove2.me/theorems/c4772e23-9cfd-5eae-beac-e73ded852615
-- title:
--   Frob Tr: is Frob Lin of mod Iso
-- statement:
--   The Frob Tr construction uses the is Frob Lin of mod Iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusSemilinearCompatible.lean#L13-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusSemilinearCompatible.lean#L13-L121

import Mathlib
import Definitions.hex_d0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingRChain
import Definitions.hex_8e.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusSemilinearCompatible
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.RingChain
open scoped TensorProduct Pointwise ChangeOfRings
open GlobalTheory GlobalTheory.RingChain GlobalTheory.RingChain.FrobTr

theorem GlobalTheory.RingChain.FrobTr.isFrobLin_of_modIso : ∀ (p k : ℕ) [Fact p.Prime] (A R : Type) [CommRing A] [CommRing R] [Algebra A R], ModIso R (p : A) → ∀ (M N M' N' : Type) [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N'] (Φ : M →ₛₗ[algebraMap A R] M') (Ψ : N →ₛₗ[algebraMap A R] N'), Function.Bijective Φ → Function.Bijective Ψ → ∀ (ψ : M →+ N) (ψ' : M' →+ N'), (∀ x, Ψ (ψ x) = ψ' (Φ x)) → IsFrobLin R p (p ^ k) ψ' → IsFrobLin A p (p ^ k) ψ := by sorry
