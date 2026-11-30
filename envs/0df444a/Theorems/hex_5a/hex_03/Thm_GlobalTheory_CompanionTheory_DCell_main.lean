-- Prove2me | Theorems.hex_5a.hex_03.Thm_GlobalTheory_CompanionTheory_DCell_main
-- name    : GlobalTheory.CompanionTheory.DCell.main
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:47:40.36101+00:00
-- url     : https://prove2.me/theorems/5a03acf0-3567-5196-9623-4befcd8a4535
-- title:
--   DCell: main
-- statement:
--   The DCell construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BruhatCellParabolicUnipotentFactorization.lean#L55-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BruhatCellParabolicUnipotentFactorization.lean#L55-L83

import Mathlib
import Definitions.hex_18.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobData
import Definitions.hex_69.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BruhatCellParabolicUnipotentFactorization
import Theorems.hex_5f.hex_fd.Thm_GlobalTheory_MiscellaneousLemmas_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DCell
open Matrix PositivityTheory.Rg.Sw
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.DCell.main : ∀ (n : ℕ) (y : PositivityTheory.Rg.Sw.GR n), ((PositivityTheory.Rg.Sw.mR y).toBlocks₂₂).det ≠ 0 → ∃ (p nbb : PositivityTheory.Rg.Sw.GR n) (c : Matrix (Fin n) (Fin n) ℂ), (PositivityTheory.Rg.Sw.mR p).toBlocks₂₁ = 0 ∧ cᴴ = c ∧ PositivityTheory.Rg.Sw.mR nbb = Matrix.fromBlocks 1 0 c 1 ∧ y = p * nbb := by sorry
