-- Prove2me | Theorems.hex_b6.hex_43.Thm_GlobalTheory_CompanionTheory_Ar_Num_Reflexive_exists_uniform_pow
-- name    : GlobalTheory.CompanionTheory.Ar.Num.Reflexive.exists_uniform_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:47:35.159696+00:00
-- url     : https://prove2.me/theorems/b6436d1f-b1e6-5aa4-a4e3-921c0090aa3a
-- title:
--   Reflexive: exists uniform pow
-- statement:
--   The Reflexive construction uses the exists uniform pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ExistsUniformDenominator.lean#L35-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ExistsUniformDenominator.lean#L35-L45

import Mathlib
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_f5.hex_18.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsUniformDenominator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.Reflexive
open GlobalTheory.CompanionTheory.Ar.Num
variable {o Ω : Type*} [CommRing o] [Field Ω] [Algebra o Ω] {E : Type*} [AddCommGroup E] [Module Ω E]

theorem GlobalTheory.CompanionTheory.Ar.Num.Reflexive.exists_uniform_pow (R : Subalgebra o Ω) (L : AddSubgroup E)
    (hL : ∀ a ∈ R, ∀ e ∈ L, a • e ∈ L) {ι : Type*} [Finite ι] (g : Ω) (hg : g ∈ R) (x : ι → E)
    (hx : ∀ i, ∃ n : ℕ, g ^ n • x i ∈ L) : ∃ n : ℕ, ∀ i, g ^ n • x i ∈ L := by sorry
