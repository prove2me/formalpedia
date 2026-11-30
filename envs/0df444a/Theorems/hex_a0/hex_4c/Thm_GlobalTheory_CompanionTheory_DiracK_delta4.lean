-- Prove2me | Theorems.hex_a0.hex_4c.Thm_GlobalTheory_CompanionTheory_DiracK_delta4
-- name    : GlobalTheory.CompanionTheory.DiracK.delta4
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:05:54.531789+00:00
-- url     : https://prove2.me/theorems/a04c60c6-3a33-5d4e-b423-53d7bd4909b7
-- title:
--   Dirac K: delta4
-- statement:
--   The Dirac K construction uses the delta4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CliffordHighestWeightVector.lean#L279-L285
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CliffordHighestWeightVector.lean#L279-L285

import Mathlib
import Definitions.hex_08.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LftMulRgt
import Definitions.hex_0a.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CliffordHighestWeightVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DiracK
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
variable {n : ℕ} {A : Type} [Ring A] [Algebra ℂ A]

theorem GlobalTheory.CompanionTheory.DiracK.delta4 (H : Fin n → Fin n → A) (a b : Fin n) :
    ∑ c, ∑ d, H c d * (if c = b then (if d = a then (2 : ℂ) • (1 : A) else 0) else 0) = (2 : ℂ) • H b a := by sorry
