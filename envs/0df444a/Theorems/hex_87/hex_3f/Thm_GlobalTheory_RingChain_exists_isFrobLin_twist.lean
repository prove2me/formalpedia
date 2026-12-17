-- Prove2me | Theorems.hex_87.hex_3f.Thm_GlobalTheory_RingChain_exists_isFrobLin_twist
-- name    : GlobalTheory.RingChain.exists_isFrobLin_twist
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:00:54.913986+00:00
-- url     : https://prove2.me/theorems/873f87f7-5bc6-5f74-a085-cbb27838fd5d
-- title:
--   Ring Chain: exists is Frob Lin twist
-- statement:
--   The Ring Chain construction uses the exists is Frob Lin twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TeichmullerExtensionOfScalars.lean#L31-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TeichmullerExtensionOfScalars.lean#L31-L135

import Mathlib
import Definitions.hex_d0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingRChain
import Definitions.hex_3c.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TeichmullerExtensionOfScalars
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory.RingChain
open scoped TensorProduct Pointwise ChangeOfRings
open GlobalTheory GlobalTheory.RingChain

theorem GlobalTheory.RingChain.exists_isFrobLin_twist (p k : ℕ) [Fact p.Prime] (R : Type) [CommRing R] (g : R) (u : Rˣ)
    (s : R →+* R ⧸ Ideal.span {g}) (hg : (p : R) ∣ g ^ p ^ k)
    (hs : ∀ r : R, ∃ x : R, s r = Ideal.Quotient.mk _ x ∧ x ^ p ^ k - r ∈ Ideal.span {(p : R)})
    (P M : Type) [AddCommGroup P] [Module R P] [AddCommGroup M] [Module R M] (lam : P →+ M)
    (e : (ModuleCat.extendScalars s).obj (ModuleCat.of R P) ≃+ M)
    (he : ∀ (r : R) (y : P), e ((Ideal.Quotient.mk _ r : R ⧸ Ideal.span {g}) ⊗ₜ[R, s] y) = r • lam y) :
    ∃ κ : M →+ P ⧸ (p : R) • (⊤ : Submodule R P),
      (∀ y, κ (lam y) = Submodule.Quotient.mk ((u : R) • y)) ∧ IsFrobLin R p (p ^ k) κ := by sorry
