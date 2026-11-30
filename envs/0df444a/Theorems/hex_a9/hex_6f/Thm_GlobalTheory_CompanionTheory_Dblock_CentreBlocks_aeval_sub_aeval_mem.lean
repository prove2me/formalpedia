-- Prove2me | Theorems.hex_a9.hex_6f.Thm_GlobalTheory_CompanionTheory_Dblock_CentreBlocks_aeval_sub_aeval_mem
-- name    : GlobalTheory.CompanionTheory.Dblock.CentreBlocks.aeval_sub_aeval_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-24T11:34:54.250834+00:00
-- url     : https://prove2.me/theorems/a96fca6a-aec4-41c8-a220-b5ddcbb77e79
-- title:
--   Centre Blocks: aeval sub aeval mem
-- statement:
--   The Centre Blocks construction uses the aeval sub aeval mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CapelliPolynomialCoefficientsIdeal.lean#L45-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CapelliPolynomialCoefficientsIdeal.lean#L45-L59

import Mathlib
import Definitions.hex_5a.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonicFactorCoefficientsIntegralStatement
import Definitions.hex_f9.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapelliPolynomialCoefficientsIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Dblock GlobalTheory.CompanionTheory.Dblock.CentreBlocks
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.CompanionTheory.Dblock.CentreBlocks.aeval_sub_aeval_mem (β D : Module.End ℂ V) (Wn I : Submodule ℂ V)
    (hβ : ∀ F ∈ I, β F ∈ I) (hD : ∀ F ∈ Wn, D F ∈ Wn) (hDβ : ∀ F ∈ Wn, D F - β F ∈ I)
    (p : ℂ[X]) : ∀ F ∈ Wn, (aeval β p) F - (aeval D p) F ∈ I := by sorry
