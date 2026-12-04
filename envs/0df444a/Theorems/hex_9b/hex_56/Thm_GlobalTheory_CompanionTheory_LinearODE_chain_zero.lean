-- Prove2me | Theorems.hex_9b.hex_56.Thm_GlobalTheory_CompanionTheory_LinearODE_chain_zero
-- name    : GlobalTheory.CompanionTheory.LinearODE.chain_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T10:10:00.175554+00:00
-- url     : https://prove2.me/theorems/9b561e17-306a-541c-b548-ec0699d955c6
-- title:
--   Linear ODE: chain zero
-- statement:
--   The Linear ODE construction uses the chain zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LinearOdeValueDeterminedByShifts.lean#L65-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LinearOdeValueDeterminedByShifts.lean#L65-L75

import Mathlib
import Definitions.hex_4f.hex_79.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_AffineGLForms_CuspInvariantsFinite_CuspInvFin
import Definitions.hex_43.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LinearOdeValueDeterminedByShifts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LinearODE

theorem GlobalTheory.CompanionTheory.LinearODE.chain_zero {F : ℕ → ℝ → ℂ} (hF : ∀ (k : ℕ) (s : ℝ), HasDerivAt (F k) (F (k + 1) s) s)
    {m : ℕ} (h : F m = 0) : ∀ k, m ≤ k → F k = 0 := by sorry
