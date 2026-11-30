-- Prove2me | Theorems.hex_b5.hex_fd.Thm_GlobalTheory_T_parabolic_decomposition_upper_half_space
-- name    : GlobalTheory.T.parabolic_decomposition_upper_half_space
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:55:17.554126+00:00
-- url     : https://prove2.me/theorems/b5fd42c9-9656-52f0-a013-7b82a3753b9a
-- title:
--   T: parabolic decomposition upper half space
-- statement:
--   The T construction uses the parabolic decomposition upper half space property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ParabolicDecompositionUpperHalfSpaceStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ParabolicDecompositionUpperHalfSpaceStatement.lean#L6-L7

import Mathlib
import Definitions.hex_df.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicDecompositionUpperHalfSpace
import Definitions.hex_18.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobData
import Definitions.hex_b4.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicDecompositionUpperHalfSpaceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.parabolic_decomposition_upper_half_space : ∀ (n : ℕ) (p : PositivityTheory.Rg.Sw.GR n), (PositivityTheory.Rg.Sw.mR p).toBlocks₂₁ = 0 → ∃ (nb ma : PositivityTheory.Rg.Sw.GR n) (b a : Matrix (Fin n) (Fin n) ℂ), bᴴ = b ∧ IsUnit a.det ∧ PositivityTheory.Rg.Sw.mR nb = PositivityTheory.Rg.Sw.nU b ∧ PositivityTheory.Rg.Sw.mR ma = Matrix.fromBlocks a 0 0 (aᴴ)⁻¹ ∧ p = nb * ma ∧ ((PositivityTheory.Rg.Sw.mR p).toBlocks₁₁ * (Complex.I • 1) + (PositivityTheory.Rg.Sw.mR p).toBlocks₁₂) * ((PositivityTheory.Rg.Sw.mR p).toBlocks₂₁ * (Complex.I • 1) + (PositivityTheory.Rg.Sw.mR p).toBlocks₂₂)⁻¹ = b + Complex.I • (a * aᴴ) := by sorry
