-- Prove2me | Theorems.hex_4e.hex_73.Thm_GlobalTheory_CompanionTheory_DCell_inG_lower
-- name    : GlobalTheory.CompanionTheory.DCell.inG_lower
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:47:38.178309+00:00
-- url     : https://prove2.me/theorems/4e73745e-fb20-5371-9e72-08372ee16e91
-- title:
--   DCell: in G lower
-- statement:
--   The DCell construction uses the in G lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BruhatCellParabolicUnipotentFactorization.lean#L43-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BruhatCellParabolicUnipotentFactorization.lean#L43-L47

import Mathlib
import Definitions.hex_18.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobData
import Definitions.hex_69.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BruhatCellParabolicUnipotentFactorization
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

theorem GlobalTheory.CompanionTheory.DCell.inG_lower (c : Matrix (Fin n) (Fin n) ℂ) (hc : cᴴ = c) :
    InG (fromBlocks 1 0 c 1 : M2 n) := by sorry
