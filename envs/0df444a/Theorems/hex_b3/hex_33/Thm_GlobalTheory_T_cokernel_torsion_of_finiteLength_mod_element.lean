-- Prove2me | Theorems.hex_b3.hex_33.Thm_GlobalTheory_T_cokernel_torsion_of_finiteLength_mod_element
-- name    : GlobalTheory.T.cokernel_torsion_of_finiteLength_mod_element
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:15:59.908983+00:00
-- url     : https://prove2.me/theorems/b3331b0b-a2ce-4bf7-af7f-d1e18ca7e731
-- title:
--   T: cokernel torsion of finite Length mod element
-- statement:
--   The T construction uses the cokernel torsion of finite Length mod element property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CokernelTorsionOfFiniteLengthModElementStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CokernelTorsionOfFiniteLengthModElementStatement.lean#L7-L8

import Mathlib
import Definitions.hex_9b.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CokernelTorsionOfFiniteLengthModElement
import Mathlib
import Definitions.hex_e0.hex_9b.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ModDepthGE
import Definitions.hex_fb.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CokernelTorsionOfFiniteLengthModElementStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cokernel_torsion_of_finiteLength_mod_element : ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (f : R), 1 ≤ ringKrullDim (R ⧸ Ideal.span {f}) → ∀ (A B : Type) [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] [Module.Finite R B] (ψ : A →ₐ[R] B), (∃ k : ℕ, ∀ x ∈ maximalIdeal R ^ k, ∀ b : B, ∃ a : A, ∃ c : B, x • b = ψ a + f • c) → ∃ s : R, s ≠ 0 ∧ ∀ b : B, s • b ∈ ψ.range := by sorry
