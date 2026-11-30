-- Prove2me | Theorems.hex_b3.hex_44.Thm_GlobalTheory_CompanionTheory_EulerThree_multipliable_cubicFactor
-- name    : GlobalTheory.CompanionTheory.EulerThree.multipliable_cubicFactor
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:51:13.37182+00:00
-- url     : https://prove2.me/theorems/b34483e0-7adc-4892-b19d-85f110043b36
-- title:
--   Euler Three: multipliable cubic Factor
-- statement:
--   The Euler Three construction uses the multipliable cubic Factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DifferentiableOnTprodCubicFactor.lean#L106-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DifferentiableOnTprodCubicFactor.lean#L106-L112

import Mathlib
import Definitions.hex_1e.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableOnTprodCubicFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EulerThree
variable {ι : Type*} {p : ι → ℕ} {a b c : ι → ℂ}

theorem GlobalTheory.CompanionTheory.EulerThree.multipliable_cubicFactor (hinj : Function.Injective p) (hp : ∀ i, 2 ≤ p i)
    (ha : ∀ i, ‖a i‖ = 1) (hb : ∀ i, ‖b i‖ = 1) (hc : ∀ i, ‖c i‖ = 1) {s : ℂ} (hs : 1 < s.re) :
    Multipliable fun i => cubicFactor (p i) (a i) (b i) (c i) s := by sorry
