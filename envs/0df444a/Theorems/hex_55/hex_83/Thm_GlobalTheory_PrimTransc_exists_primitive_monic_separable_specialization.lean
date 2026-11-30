-- Prove2me | Theorems.hex_55.hex_83.Thm_GlobalTheory_PrimTransc_exists_primitive_monic_separable_specialization
-- name    : GlobalTheory.PrimTransc.exists_primitive_monic_separable_specialization
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-24T18:54:32.395902+00:00
-- url     : https://prove2.me/theorems/55837f58-bfe3-4d11-8b58-d2bcdcc67ed2
-- title:
--   Prim Transc: exists primitive monic separable specialization
-- statement:
--   The Prim Transc construction uses the exists primitive monic separable specialization property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPrimitiveMonicSeparableSpecialization.lean#L56-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPrimitiveMonicSeparableSpecialization.lean#L56-L132

import Mathlib
import Definitions.hex_68.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsTerRest
import Definitions.hex_1d.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimitiveMonicSeparableSpecialization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial IntermediateField
noncomputable section
open GlobalTheory GlobalTheory.PrimTransc

theorem GlobalTheory.PrimTransc.exists_primitive_monic_separable_specialization :
    ∀ (K : Type) [Field K] [CharZero K] (D : ℕ) (x : Fin D → K), IsTranscendenceBasis ℚ x →
      ∀ (J : Type) [Finite J] (e : J → K), ∃ (P : Polynomial (MvPolynomial (Fin D) ℚ))
        (ψ : AdjoinRoot P →ₐ[ℚ] K) (g : K) (c : Fin D → ℚ), P.Monic ∧ Function.Injective ψ ∧
        (∀ i, ψ (AdjoinRoot.of P (MvPolynomial.X i)) = x i) ∧ g ≠ 0 ∧ (∀ j, g * e j ∈ ψ.range) ∧
        (P.map (MvPolynomial.eval c)).Separable := by sorry
