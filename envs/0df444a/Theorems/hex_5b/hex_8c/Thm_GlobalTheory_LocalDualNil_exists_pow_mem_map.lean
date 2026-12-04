-- Prove2me | Theorems.hex_5b.hex_8c.Thm_GlobalTheory_LocalDualNil_exists_pow_mem_map
-- name    : GlobalTheory.LocalDualNil.exists_pow_mem_map
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:37:52.510819+00:00
-- url     : https://prove2.me/theorems/5b8c3170-bc8e-5548-9808-65204984fcf6
-- title:
--   Local Dual Nil: exists pow mem map
-- statement:
--   The Local Dual Nil construction uses the exists pow mem map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniformConvolutionPowApplyMemLocalDual.lean#L8-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniformConvolutionPowApplyMemLocalDual.lean#L8-L32

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_5e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvDer
import Definitions.hex_ee.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformConvolutionPowApplyMemLocalDual
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat GlobalTheory.LawDer
open GlobalTheory GlobalTheory.LocalDualNil

theorem GlobalTheory.LocalDualNil.exists_pow_mem_map {O R : Type*} [CommRing O] [CommRing R] [Algebra O R]
    [Module.Finite O R] [IsLocalRing R] (ε : R →ₐ[O] O) (m : Ideal O) (hm : m.IsMaximal) :
    ∃ r : ℕ, ∀ φ : R, ε φ ∈ m → ∀ s, r ≤ s → φ ^ s ∈ m.map (algebraMap O R) := by sorry
