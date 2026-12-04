-- Prove2me | Theorems.hex_49.hex_56.Thm_P2M_Formalism_L2_PairingIndexBounds_Eq_J_Copies_unitaryData__17cb617723dc
-- name    : P2M_Formalism_L2_PairingIndexBounds_Eq_J_Copies_unitaryData__17cb617723dc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:35:56.831488+00:00
-- url     : https://prove2.me/theorems/495620be-81cb-51fe-ba27-071410e189cc
-- title:
--   P2 M Formalism L2 Pairing Index Bounds Eq J Copies unitary Data  17cb617723dc: P2 M Formalism L2 Pairing Index Bounds Eq J Copies unitary Data  17cb617723dc
-- statement:
--   The P2 M Formalism L2 Pairing Index Bounds Eq J Copies unitary Data  17cb617723dc construction uses the P2 M Formalism L2 Pairing Index Bounds Eq J Copies unitary Data  17cb617723dc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/IntegralSquareRoots/CharSingle.lean#L89-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/IntegralSquareRoots/CharSingle.lean#L89-L162

import Definitions.hex_5e.hex_53.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_CardSmulMem
import Definitions.hex_24.hex_21.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_CharSingle
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Classical
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq.J
open Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Eq
variable {ι : Type} [Fintype ι] {V V₁ : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V₁] [Module ℂ V₁]
variable {e : V ≃ₗ[ℂ] (ι → V₁)} {H : Sesq V} {H₁ : Sesq V₁} {α : V → ℂ} {α₁ : V₁ → ℂ}
  {Λ : AddSubgroup V} {Λ₁ : AddSubgroup V₁} {δ Ae : V ≃ₗ[ℂ] V} {δ₁ Ae₁ : V₁ ≃ₗ[ℂ] V₁}

theorem P2M_Formalism_L2_PairingIndexBounds_Eq_J_Copies_unitaryData__17cb617723dc (c : Copies e H H₁ α α₁ Λ Λ₁ δ Ae δ₁ Ae₁) (i₀ : ι) (hU : UnitaryData H Λ α δ Ae)
    (hH₁ : IsHerm H₁) (hP₁ : IsPosDef H₁) (hI₁ : IsIsom H₁ H₁ (δ₁ : V₁ →ₗ[ℂ] V₁)) (hA₁ : ∀ x, Ae₁ x = x - δ₁.symm x)
    (h0 : α₁ 0 = 1) (hαδ : ∀ x, α₁ (δ₁ x) = α₁ x) : UnitaryData H₁ Λ₁ α₁ δ₁ Ae₁ := by sorry

alias «Formalism».«L2».«PairingIndexBounds».«Eq».«J».«Copies».«unitaryData₁» := P2M_Formalism_L2_PairingIndexBounds_Eq_J_Copies_unitaryData__17cb617723dc
