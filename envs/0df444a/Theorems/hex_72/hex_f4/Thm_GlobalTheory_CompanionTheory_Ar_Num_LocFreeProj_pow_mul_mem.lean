-- Prove2me | Theorems.hex_72.hex_f4.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeProj_pow_mul_mem
-- name    : GlobalTheory.CompanionTheory.Ar.Num.LocFreeProj.pow_mul_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:46:51.397162+00:00
-- url     : https://prove2.me/theorems/72f4f3bc-55c1-5a6a-a733-fe2e66c63285
-- title:
--   Loc Free Proj: pow mul mem
-- statement:
--   The Loc Free Proj construction uses the pow mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/LocallyFreeFiniteProjectiveBaseChange.lean#L56-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/LocallyFreeFiniteProjectiveBaseChange.lean#L56-L60

import Mathlib
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_3b.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeFiniteProjectiveBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.LocFreeProj
open GlobalTheory.CompanionTheory.Ar.Num TensorProduct
variable {o Ω : Type*} [CommRing o] [Field Ω] [Algebra o Ω] {R : Subalgebra o Ω}
  {E : Type*} [AddCommGroup E] [Module Ω E]

theorem GlobalTheory.CompanionTheory.Ar.Num.LocFreeProj.pow_mul_mem (f : R) {n m : ℕ} (hnm : n ≤ m) {a : Ω}
    (h : (f : Ω) ^ n * a ∈ R) : (f : Ω) ^ m * a ∈ R := by sorry
