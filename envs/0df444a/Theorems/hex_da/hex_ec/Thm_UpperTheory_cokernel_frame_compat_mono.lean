-- Prove2me | Theorems.hex_da.hex_ec.Thm_UpperTheory_cokernel_frame_compat_mono
-- name    : UpperTheory.cokernel_frame_compat_mono
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:04:03.906861+00:00
-- url     : https://prove2.me/theorems/daecf9bf-abd6-5dc0-b353-67c68cbac5a8
-- title:
--   Upper Theory: cokernel frame compat mono
-- statement:
--   The Upper Theory construction uses the cokernel frame compat mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/CokernelFrameCompatMono.lean#L15-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/CokernelFrameCompatMono.lean#L15-L42

import Mathlib
import Definitions.hex_88.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFrameOfBijectiveStalk
import Definitions.hex_c2.hex_9d.Def_Development_AutomorphicArithmetic_DivisorFrames_CokernelFrameCompatMono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace GlobalTheory GlobalTheory.VB
open GlobalTheory.QCoh (pullbackSections)
open GlobalTheory.Twist (resM)

theorem UpperTheory.cokernel_frame_compat_mono :
    ∀ (X : Scheme.{0}) (E A A' : X.Modules) (u : A ⟶ E) (v : A' ⟶ E) (m r : ℕ) (e : Fin m ⊕ Fin r → Γ(E, ⊤))
        (a : Fin m → Fin r → Γ(X, ⊤)), Mono u → Mono v → IsFrame e →
        IsFrame (fun k => (cokernel.π u).app ⊤ (e (Sum.inr k))) →
        (∀ i, (cokernel.π u).app ⊤ (e (Sum.inl i)) = ∑ k, a i k • (cokernel.π u).app ⊤ (e (Sum.inr k))) →
        IsFrame (fun k => (cokernel.π v).app ⊤ (e (Sum.inr k))) →
        (∀ i, (cokernel.π v).app ⊤ (e (Sum.inl i)) = ∑ k, a i k • (cokernel.π v).app ⊤ (e (Sum.inr k))) →
        ∃ φ : A ≅ A', φ.hom ≫ v = u := by sorry
