-- Prove2me | Theorems.hex_a1.hex_12.Thm_GlobalTheory_LKCent_baseChange_centralizer
-- name    : GlobalTheory.LKCent.baseChange_centralizer
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:29:14.585813+00:00
-- url     : https://prove2.me/theorems/a11240a2-747c-5ea4-8785-30b8acdbc39b
-- title:
--   LKCent: base Change centralizer
-- statement:
--   The LKCent construction uses the base Change centralizer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentralizerSimilitudeBaseChange.lean#L15-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentralizerSimilitudeBaseChange.lean#L15-L51

import Mathlib
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSub
import Definitions.hex_79.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsEquivalenceFiniteEtaleBaseChangeResidueField
import Definitions.hex_49.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatDegreeMinpolyLeBaseChange
import Definitions.hex_77.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjoinRootEquivMk
import Definitions.hex_d0.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralizerSimilitudeBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.LKCent
open GlobalTheory.LKTorus

theorem GlobalTheory.LKCent.baseChange_centralizer (K k B A : Type) [Field K] [Field k] [Algebra K k] [Ring B]
    [Algebra K B] [Ring A] [Algebra K A] (γ : B) (f : A →ₐ[K] B) (hf : Function.Injective f)
    (hcent : ∀ x : B, x * γ = γ * x ↔ x ∈ Set.range f) :
    Function.Injective (Algebra.TensorProduct.map (AlgHom.id k k) f) ∧
      ∀ y : k ⊗[K] B, y * ((1 : k) ⊗ₜ[K] γ) = ((1 : k) ⊗ₜ[K] γ) * y ↔
        y ∈ Set.range (Algebra.TensorProduct.map (AlgHom.id k k) f) := by sorry
