-- Prove2me | Theorems.hex_b3.hex_00.Thm_GlobalTheory_CompanionTheory_EulerThree_differentiableOn_tprod_cubicFactor
-- name    : GlobalTheory.CompanionTheory.EulerThree.differentiableOn_tprod_cubicFactor
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:50:57.431875+00:00
-- url     : https://prove2.me/theorems/b3002411-473a-48a0-a6a8-844324c29aa8
-- title:
--   Euler Three: differentiable On tprod cubic Factor
-- statement:
--   The Euler Three construction uses the differentiable On tprod cubic Factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DifferentiableOnTprodCubicFactor.lean#L114-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DifferentiableOnTprodCubicFactor.lean#L114-L143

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

theorem GlobalTheory.CompanionTheory.EulerThree.differentiableOn_tprod_cubicFactor (hinj : Function.Injective p) (hp : ∀ i, 2 ≤ p i)
    (ha : ∀ i, ‖a i‖ = 1) (hb : ∀ i, ‖b i‖ = 1) (hc : ∀ i, ‖c i‖ = 1) :
    DifferentiableOn ℂ (fun s => ∏' i, cubicFactor (p i) (a i) (b i) (c i) s)
      {s : ℂ | 1 < s.re} := by sorry
