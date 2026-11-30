-- Prove2me | Theorems.hex_6e.hex_b8.Thm_GlobalTheory_kummer_uniformiser_tensor_isReduced
-- name    : GlobalTheory.kummer_uniformiser_tensor_isReduced
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:31:58.803627+00:00
-- url     : https://prove2.me/theorems/6eb803ac-a79f-5793-9a8c-1bfb0a7c0e1e
-- title:
--   Global Theory: kummer uniformiser tensor is Reduced
-- statement:
--   The Global Theory construction uses the kummer uniformiser tensor is Reduced property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KummerUniformiserAdjoinRootTensorIsReduced.lean#L67-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KummerUniformiserAdjoinRootTensorIsReduced.lean#L67-L95

import Mathlib
import Definitions.hex_5c.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerUniformiserAdjoinRootTensorIsReduced
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
open GlobalTheory
open Polynomial TensorProduct

theorem GlobalTheory.kummer_uniformiser_tensor_isReduced : ∀ (S K L : Type) [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    [Field K] [Algebra S K] [IsFractionRing S K] [Field L] [Algebra K L] [Algebra S L] [IsScalarTower S K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] (π : S) (e : ℕ) (D : Type) [CommRing D] [Algebra S D],
    Nonempty (D ≃ₐ[S] AdjoinRoot (Polynomial.X ^ e - Polynomial.C π)) → Irreducible π → IsUnit (e : S) →
    IsReduced (TensorProduct S D L) := by sorry
