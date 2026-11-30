-- Prove2me | Theorems.hex_74.hex_ef.Thm_GlobalTheory_CompanionTheory_DiracK_u_bracket
-- name    : GlobalTheory.CompanionTheory.DiracK.u_bracket
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:05:52.651637+00:00
-- url     : https://prove2.me/theorems/74efb779-cfc4-5877-a99e-66dfd82a03ed
-- title:
--   Dirac K: u bracket
-- statement:
--   The Dirac K construction uses the u bracket property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CliffordHighestWeightVector.lean#L50-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CliffordHighestWeightVector.lean#L50-L69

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
variable {n : ℕ} {A : Type} [Ring A] [Algebra ℂ A] (g : Fin n → Fin n → A)
variable {g}
variable (hg : ∀ a b d e, g a b * g d e + g d e * g a b = if a = e ∧ b = d then (2 : ℂ) • (1 : A) else 0)
include hg

theorem GlobalTheory.CompanionTheory.DiracK.u_bracket (a b d e : Fin n) :
    uF g a b * uF g d e - uF g d e * uF g a b =
      (if b = d then (2 : ℂ) • uF g a e else 0) - (if a = e then (2 : ℂ) • uF g d b else 0) := by sorry
