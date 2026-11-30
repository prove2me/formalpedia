-- Prove2me | Theorems.hex_d5.hex_68.Thm_GlobalTheory_CompanionTheory_RealCountG_DomA_bd_single
-- name    : GlobalTheory.CompanionTheory.RealCountG.DomA.bd_single
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:05:13.774573+00:00
-- url     : https://prove2.me/theorems/d56882d6-1427-5918-9067-74f50333a8bd
-- title:
--   Dom A: bd single
-- statement:
--   The Dom A construction uses the bd single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominanceOfWeylCharacterCoeff.lean#L105-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominanceOfWeylCharacterCoeff.lean#L105-L112

import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_84.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CPoly
import Definitions.hex_b4.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominanceOfWeylCharacterCoeff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCount.Tope
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCountG GlobalTheory.CompanionTheory.RealCountG.DomA
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.RealCountG.DomA.bd_single (φ : (Fin n → ℤ) →+ ℤ) (m : Fin n → ℤ) (r : ℂ) :
    Bd φ (AddMonoidAlgebra.single m r) (φ m) := by sorry
