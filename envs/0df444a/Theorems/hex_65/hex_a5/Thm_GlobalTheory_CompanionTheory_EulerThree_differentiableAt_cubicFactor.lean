-- Prove2me | Theorems.hex_65.hex_a5.Thm_GlobalTheory_CompanionTheory_EulerThree_differentiableAt_cubicFactor
-- name    : GlobalTheory.CompanionTheory.EulerThree.differentiableAt_cubicFactor
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:21:17.838672+00:00
-- url     : https://prove2.me/theorems/65a53967-c34c-4a70-b561-df359307303d
-- title:
--   Euler Three: differentiable At cubic Factor
-- statement:
--   The Euler Three construction uses the differentiable At cubic Factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DifferentiableOnTprodCubicFactor.lean#L86-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DifferentiableOnTprodCubicFactor.lean#L86-L98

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

theorem GlobalTheory.CompanionTheory.EulerThree.differentiableAt_cubicFactor {p : ℕ} (hp : 2 ≤ p) {a b c s : ℂ} (ha : ‖a‖ = 1)
    (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hs : 1 ≤ s.re) :
    DifferentiableAt ℂ (fun z => cubicFactor p a b c z) s := by sorry
