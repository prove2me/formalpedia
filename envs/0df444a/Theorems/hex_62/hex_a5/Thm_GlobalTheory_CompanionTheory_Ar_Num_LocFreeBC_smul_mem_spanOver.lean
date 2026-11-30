-- Prove2me | Theorems.hex_62.hex_a5.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeBC_smul_mem_spanOver
-- name    : GlobalTheory.CompanionTheory.Ar.Num.LocFreeBC.smul_mem_spanOver
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:47:58.485041+00:00
-- url     : https://prove2.me/theorems/62a5b573-1012-5f81-85da-61244a7956b2
-- title:
--   Loc Free BC: smul mem span Over
-- statement:
--   The Loc Free BC construction uses the smul mem span Over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/MemSpanOverOfMem.lean#L10-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/MemSpanOverOfMem.lean#L10-L19

import Mathlib
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_bd.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemSpanOverOfMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.LocFreeBC
open GlobalTheory.CompanionTheory.Ar.Num
variable {o Ω : Type*} [CommRing o] [Field Ω] [Algebra o Ω] {E : Type*} [AddCommGroup E] [Module Ω E]

theorem GlobalTheory.CompanionTheory.Ar.Num.LocFreeBC.smul_mem_spanOver (R : Subalgebra o Ω) (S : Set E) {a : Ω} (ha : a ∈ R) {e : E}
    (he : e ∈ spanOver R S) : a • e ∈ spanOver R S := by sorry
