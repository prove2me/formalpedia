-- Prove2me | Theorems.hex_7e.hex_9f.Thm_GlobalTheory_CompanionTheory_Counting_card_comap_mul_card_ker_mul_card_eq
-- name    : GlobalTheory.CompanionTheory.Counting.card_comap_mul_card_ker_mul_card_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T03:40:14.013415+00:00
-- url     : https://prove2.me/theorems/7e9fe268-7f12-584a-8bbe-9ef54a97eec0
-- title:
--   Counting: card comap mul card ker mul card eq
-- statement:
--   The Counting construction uses the card comap mul card ker mul card eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CardComapMulCardKerMulCardEq.lean#L9-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CardComapMulCardKerMulCardEq.lean#L9-L28

import Mathlib
import Definitions.hex_43.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DoubleAnnihilatorEqSelfStatement
import Definitions.hex_b9.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AnnihilatorIntersectionCardStatement
import Definitions.hex_9f.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardComapEqCardKerMulCardRangeInf
import Definitions.hex_7e.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardEqCardKerMulCardRange
import Definitions.hex_01.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardComapMulCardKerMulCardEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Counting

theorem GlobalTheory.CompanionTheory.Counting.card_comap_mul_card_ker_mul_card_eq :
    ∀ (n : ℕ) [NeZero n] (H H' P P' : Type) [AddCommGroup H] [Module (ZMod n) H] [Finite H] [AddCommGroup H'] [Module (ZMod n) H'] [Finite H'] [AddCommGroup P] [Module (ZMod n) P] [Finite P] [AddCommGroup P'] [Module (ZMod n) P'] [Finite P'] (B : P' →ₗ[ZMod n] P →ₗ[ZMod n] ZMod n), Function.Injective B → Function.Injective B.flip → ∀ (loc : H →ₗ[ZMod n] P) (loc' : H' →ₗ[ZMod n] P'), LinearMap.range loc = (⨅ y ∈ LinearMap.range loc', LinearMap.ker (B y)) → ∀ L : Submodule (ZMod n) P, Nat.card ↥(L.comap loc) * Nat.card ↥(LinearMap.ker loc') * Nat.card P = Nat.card ↥((⨅ x ∈ L, LinearMap.ker (B.flip x)).comap loc') * Nat.card H * Nat.card ↥L := by sorry
