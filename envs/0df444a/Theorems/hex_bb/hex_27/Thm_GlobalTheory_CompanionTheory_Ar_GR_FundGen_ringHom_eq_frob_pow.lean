-- Prove2me | Theorems.hex_bb.hex_27.Thm_GlobalTheory_CompanionTheory_Ar_GR_FundGen_ringHom_eq_frob_pow
-- name    : GlobalTheory.CompanionTheory.Ar.GR.FundGen.ringHom_eq_frob_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:56:06.717501+00:00
-- url     : https://prove2.me/theorems/bb2729cc-9c9a-4d78-8806-7c9c76c92135
-- title:
--   Fund Gen: ring Hom eq frob pow
-- statement:
--   The Fund Gen construction uses the ring Hom eq frob pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/TeichmullerCharacterOrderGenerates.lean#L8-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/TeichmullerCharacterOrderGenerates.lean#L8-L33

import Mathlib
import Definitions.hex_70.hex_99.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TeichmullerCharacterOrderGenerates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix TensorProduct
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GR GlobalTheory.CompanionTheory.Ar.GR.FundGen

theorem GlobalTheory.CompanionTheory.Ar.GR.FundGen.ringHom_eq_frob_pow (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Fintype F] [CharP F p]
    (f : ℕ) (hc : Fintype.card F = p ^ f) (α : F →+* F) :
    ∃ n < f, ∀ a, α a = a ^ p ^ n := by sorry
