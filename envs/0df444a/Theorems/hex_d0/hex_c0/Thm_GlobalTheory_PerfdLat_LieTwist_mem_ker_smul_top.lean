-- Prove2me | Theorems.hex_d0.hex_c0.Thm_GlobalTheory_PerfdLat_LieTwist_mem_ker_smul_top
-- name    : GlobalTheory.PerfdLat.LieTwist.mem_ker_smul_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:39:16.96597+00:00
-- url     : https://prove2.me/theorems/d0c00a1d-9068-55c3-a099-2140186975d2
-- title:
--   Lie Twist: mem ker smul top
-- statement:
--   The Lie Twist construction uses the mem ker smul top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LLEquivLieTwist.lean#L15-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LLEquivLieTwist.lean#L15-L36

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_8b.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveRangeOfCompEqSmul
import Definitions.hex_ee.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaSubOneMemJacobson
import Definitions.hex_3d.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LLEquivLieTwist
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
open CategoryTheory WittVector TensorProduct GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published GlobalTheory.PerfdLat
open scoped ChangeOfRings Pointwise
open GlobalTheory GlobalTheory.PerfdLat GlobalTheory.PerfdLat.LieTwist

theorem GlobalTheory.PerfdLat.LieTwist.mem_ker_smul_top {A R M : Type} [CommRing A] [CommRing R] [AddCommGroup M] [Module A M]
    [Module.Finite A M] [Module.Projective A M] {h : ℕ} (hr : ∀ q, Module.rankAtStalk (R := A) M q = h)
    (u : (Fin h → A) →ₗ[A] M) (w : M →ₗ[A] Fin h → A) {a : A} (ψ : A →+* R) (hψ : Function.Surjective ψ)
    (ha : IsSMulRegular R (ψ a)) (hc : ∀ x, w (u x) = a • x) (m : M) (hm : piMap ψ _ (w m) = 0) :
    m ∈ RingHom.ker ψ • (⊤ : Submodule A M) := by sorry
