-- Prove2me | Theorems.hex_72.hex_36.Thm_GlobalTheory_CompanionTheory_TraceSpec_exists_spec
-- name    : GlobalTheory.CompanionTheory.TraceSpec.exists_spec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:19:52.950342+00:00
-- url     : https://prove2.me/theorems/72362cad-245b-54fc-b8bb-bfc2dbf834ca
-- title:
--   Trace Spec: exists spec
-- statement:
--   The Trace Spec construction uses the exists spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TraceIntegralSubringExtension.lean#L180-L270
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TraceIntegralSubringExtension.lean#L180-L270

import Mathlib
import Definitions.hex_67.hex_65.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TracePowerSumModEq
import Definitions.hex_1f.hex_27.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TraceIntegralSubringExtension
import Theorems.hex_a6.hex_ad.Thm_GlobalTheory_TraceAeval_powMat_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Module
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TraceSpec
open GlobalTheory.TraceAeval (powMat powMat_map)

theorem GlobalTheory.CompanionTheory.TraceSpec.exists_spec {K L : Type} [Field K] [Field L] [CharZero K] [Algebra K L]
    [FiniteDimensional K L] (B₀ : Finset L) (x : L) :
    ∃ B' : Finset K, ∀ A' : Subring K, (↑B' : Set K) ⊆ A' →
      ∃ (A : Subring L) (hA : ∀ a : A', algebraMap K L a ∈ A) (_ : (↑B₀ : Set L) ⊆ A)
        (hx : x ∈ A) (ht : Algebra.trace K L x ∈ A'),
        ∀ (C : Type) [Field C] [IsAlgClosed C] (ev : A' →+* C), (∀ a, IsAlgebraic ℤ (ev a)) →
          ∃ (n : ℕ) (ev' : Fin n → (A →+* C)),
            (∀ j (a : A'), ev' j ⟨algebraMap K L a, hA a⟩ = ev a) ∧
            (∀ j a, IsAlgebraic ℤ (ev' j a)) ∧ ev ⟨_, ht⟩ = ∑ j, ev' j ⟨x, hx⟩ := by sorry
