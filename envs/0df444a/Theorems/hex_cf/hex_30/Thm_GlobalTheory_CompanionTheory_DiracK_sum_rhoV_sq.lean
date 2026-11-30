-- Prove2me | Theorems.hex_cf.hex_30.Thm_GlobalTheory_CompanionTheory_DiracK_sum_rhoV_sq
-- name    : GlobalTheory.CompanionTheory.DiracK.sum_rhoV_sq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:05:52.565553+00:00
-- url     : https://prove2.me/theorems/cf30ba9c-5653-5a7c-8b3f-463efb8032de
-- title:
--   Dirac K: sum rho V sq
-- statement:
--   The Dirac K construction uses the sum rho V sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CliffordHighestWeightVector.lean#L394-L408
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CliffordHighestWeightVector.lean#L394-L408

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

theorem GlobalTheory.CompanionTheory.DiracK.sum_rhoV_sq (n : ℕ) : ∑ a, (rhoV n a) ^ 2 = ((n : ℝ) ^ 3 - n) / 12 := by sorry
