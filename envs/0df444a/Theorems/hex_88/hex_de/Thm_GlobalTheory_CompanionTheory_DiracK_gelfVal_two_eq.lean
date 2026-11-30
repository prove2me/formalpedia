-- Prove2me | Theorems.hex_88.hex_de.Thm_GlobalTheory_CompanionTheory_DiracK_gelfVal_two_eq
-- name    : GlobalTheory.CompanionTheory.DiracK.gelfVal_two_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:05:47.528135+00:00
-- url     : https://prove2.me/theorems/88dec19c-5c55-53aa-88e7-ab2230d6b133
-- title:
--   Dirac K: gelf Val two eq
-- statement:
--   The Dirac K construction uses the gelf Val two eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CliffordHighestWeightVector.lean#L410-L463
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CliffordHighestWeightVector.lean#L410-L463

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

theorem GlobalTheory.CompanionTheory.DiracK.gelfVal_two_eq (n : ℕ) (χ : Fin n → ℂ) :
    GlobalTheory.Dec.gelfVal χ 2 = ∑ a, χ a ^ 2 - ∑ a, ((rhoV n a : ℝ) : ℂ) ^ 2 := by sorry
