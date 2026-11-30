-- Prove2me | Theorems.hex_99.hex_b8.Thm_GlobalTheory_KZ_ES_RootGal_apply_eq_sl
-- name    : GlobalTheory.KZ.ES.RootGal.apply_eq_sl
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:45:20.848063+00:00
-- url     : https://prove2.me/theorems/99b8836f-4208-4713-b221-1415e2061342
-- title:
--   Root Gal: apply eq sl
-- statement:
--   The Root Gal construction uses the apply eq sl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/RootFFiniteGaloisIsPGroup.lean#L203-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/RootFFiniteGaloisIsPGroup.lean#L203-L235

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_73.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLevelMulPowOfInvariantModPow
import Definitions.hex_7f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RootFFiniteGaloisIsPGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES IntermediateField
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.ES GlobalTheory.KZ.ES.RootGal
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}

theorem GlobalTheory.KZ.ES.RootGal.apply_eq_sl (X : Tower Ω ε) (M₀ : ℕ) (E : IntermediateField (levF X M₀) (AlgebraicClosure X.K))
    (τ : E ≃ₐ[levF X M₀] E) (f₀ : X.K) (h₀ : algebraMap X.K (AlgebraicClosure X.K) f₀ ∈ E)
    (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma M₀)
    (hτ : (τ ⟨_, h₀⟩ : AlgebraicClosure X.K) = algebraMap X.K (AlgebraicClosure X.K) (X.sl (ofSL γ) f₀))
    (x : AlgebraicClosure X.K) (hx : x ∈ (levF X M₀)⟮algebraMap X.K (AlgebraicClosure X.K) f₀⟯) :
    ∃ (f : X.K) (h : x ∈ E), algebraMap X.K (AlgebraicClosure X.K) f = x ∧
      (τ ⟨x, h⟩ : AlgebraicClosure X.K) = algebraMap X.K (AlgebraicClosure X.K) (X.sl (ofSL γ) f) := by sorry
