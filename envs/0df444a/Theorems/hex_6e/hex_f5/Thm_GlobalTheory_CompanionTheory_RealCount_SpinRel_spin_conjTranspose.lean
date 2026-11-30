-- Prove2me | Theorems.hex_6e.hex_f5.Thm_GlobalTheory_CompanionTheory_RealCount_SpinRel_spin_conjTranspose
-- name    : GlobalTheory.CompanionTheory.RealCount.SpinRel.spin_conjTranspose
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:03:18.170702+00:00
-- url     : https://prove2.me/theorems/6ef56571-3135-58eb-a197-15a3dd5f2735
-- title:
--   Spin Rel: spin conj Transpose
-- statement:
--   The Spin Rel construction uses the spin conj Transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SpinGlRelationsAdjoint.lean#L100-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SpinGlRelationsAdjoint.lean#L100-L106

import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_45.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpinGlRelationsAdjoint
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCount.SpinRel
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.RealCount.SpinRel.spin_conjTranspose {c : Fin n → Fin n → Matrix ι ι ℂ} (hc : IsCliff c) (a b : Fin n) :
    (spinM c a b)ᴴ = spinM c b a := by sorry
