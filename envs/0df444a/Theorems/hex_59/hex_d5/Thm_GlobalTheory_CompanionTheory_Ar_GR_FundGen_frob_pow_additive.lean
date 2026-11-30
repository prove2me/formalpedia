-- Prove2me | Theorems.hex_59.hex_d5.Thm_GlobalTheory_CompanionTheory_Ar_GR_FundGen_frob_pow_additive
-- name    : GlobalTheory.CompanionTheory.Ar.GR.FundGen.frob_pow_additive
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:13:01.272369+00:00
-- url     : https://prove2.me/theorems/59d5b0a0-2351-4ec9-98f4-898d459d3171
-- title:
--   Fund Gen: frob pow additive
-- statement:
--   The Fund Gen construction uses the frob pow additive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/TeichmullerCharacterOrderGenerates.lean#L96-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/TeichmullerCharacterOrderGenerates.lean#L96-L104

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

theorem GlobalTheory.CompanionTheory.Ar.GR.FundGen.frob_pow_additive {R : Type} [CommRing R] (p : ℕ) [Fact p.Prime] (F : Type) [Field F]
    [CharP F p] (σ : MulChar F R)
    (hσ : ∀ a b, σ (a + b) - σ a - σ b ∈ Ideal.span {(p : R)}) (n : ℕ) (a b : F) :
    (σ ^ p ^ n) (a + b) - (σ ^ p ^ n) a - (σ ^ p ^ n) b ∈ Ideal.span {(p : R)} := by sorry
