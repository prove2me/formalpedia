-- Prove2me | Theorems.hex_51.hex_a1.Thm_GlobalTheory_cokernel_torsion_of_finiteLength_mod
-- name    : GlobalTheory.cokernel_torsion_of_finiteLength_mod
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:24:34.303588+00:00
-- url     : https://prove2.me/theorems/51a18c9a-9f73-529a-8804-bb8ef6a5b206
-- title:
--   Global Theory: cokernel torsion of finite Length mod
-- statement:
--   The Global Theory construction uses the cokernel torsion of finite Length mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CokernelTorsionOfFiniteLengthModElement.lean#L26-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CokernelTorsionOfFiniteLengthModElement.lean#L26-L67

import Mathlib
import Definitions.hex_e0.hex_9b.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ModDepthGE
import Definitions.hex_9b.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CokernelTorsionOfFiniteLengthModElement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory

theorem GlobalTheory.cokernel_torsion_of_finiteLength_mod : ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (f : R), 1 ≤ ringKrullDim (R ⧸ Ideal.span {f}) → ∀ (A B : Type) [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] [Module.Finite R B] (ψ : A →ₐ[R] B), (∃ k : ℕ, ∀ x ∈ maximalIdeal R ^ k, ∀ b : B, ∃ a : A, ∃ c : B, x • b = ψ a + f • c) → ∃ s : R, s ≠ 0 ∧ ∀ b : B, s • b ∈ ψ.range := by sorry
