-- Prove2me | Theorems.hex_c8.hex_53.Thm_GlobalTheory_isUnit_det_of_bicharacter_of_dvd_trace
-- name    : GlobalTheory.isUnit_det_of_bicharacter_of_dvd_trace
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T00:34:29.917804+00:00
-- url     : https://prove2.me/theorems/c853721c-f288-4ba8-a0df-fc71af38c4dd
-- title:
--   Global Theory: is Unit det of bicharacter of dvd trace
-- statement:
--   The Global Theory construction uses the is Unit det of bicharacter of dvd trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/IsUnitDetPairingOfBicharacterOfDvdTrace.lean#L23-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/IsUnitDetPairingOfBicharacterOfDvdTrace.lean#L23-L93

import Mathlib
import Definitions.hex_4c.hex_84.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DetBicharacterPowFour
import Definitions.hex_b1.hex_15.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CardAlgHomReducedTraceSum
import Definitions.hex_bf.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsUnitDetPairingOfBicharacterOfDvdTrace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory

theorem GlobalTheory.isUnit_det_of_bicharacter_of_dvd_trace :
    ∀ (O H K Γ : Type) [CommRing O] [IsDomain O] [CommRing H] [Algebra O H] [Field K] [IsAlgClosed K] [Algebra O K] [CommGroup Γ] (r : ℕ) (b : Module.Basis (Fin r) O H) (D : Matrix (Fin r) (Fin r) O) (pt : Γ → (H →ₐ[O] K)) (X : Γ → Γ → K) (c : O), Function.Injective (algebraMap O K) → IsReduced (K ⊗[O] H) → Function.Bijective pt → (∀ a a', X a a' = ∑ i, ∑ j, algebraMap O K (D i j) * pt a (b i) * pt a' (b j)) → (∀ a b, X a b ≠ 0) → (∀ a a' b, X (a * a') b = X a b * X a' b) → (∀ a b b', X a (b * b') = X a b * X a b') → (∀ a, (∀ b, X a b = 1) → a = 1) → c ≠ 0 → (r : O) = c ^ 2 → (∀ h : H, c ∣ Algebra.trace O H h) → IsUnit D.det := by sorry
