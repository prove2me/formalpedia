-- Prove2me | Theorems.hex_a6.hex_78.Thm_GlobalTheory_CompanionTheory_RealCount_LemmaH_eq_of_dom
-- name    : GlobalTheory.CompanionTheory.RealCount.LemmaH.eq_of_dom
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:01:42.643158+00:00
-- url     : https://prove2.me/theorems/a6783e3e-f14e-510d-844f-c19177556c86
-- title:
--   Lemma H: eq of dom
-- statement:
--   The Lemma H construction uses the eq of dom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominantEqOfNormGe.lean#L222-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominantEqOfNormGe.lean#L222-L268

import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_2d.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantEqOfNormGe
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
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCount.LemmaH

theorem GlobalTheory.CompanionTheory.RealCount.LemmaH.eq_of_dom (N : ℕ) (m y : ℕ → ℝ)
    (hs : ∀ i, i < N → 1 ≤ (m i + y i) - (m (i + 1) + y (i + 1)))
    (hdom : ∀ j, j ≤ N + 1 → ∑ i ∈ Finset.range j, y i ≤ ∑ i ∈ Finset.range j, m i)
    (htot : ∑ i ∈ Finset.range (N + 1), y i = ∑ i ∈ Finset.range (N + 1), m i)
    (hsq : ∑ i ∈ Finset.range (N + 1), (m i) ^ 2 ≤ ∑ i ∈ Finset.range (N + 1), (y i) ^ 2) :
    ∀ i, i < N + 1 → y i = m i := by sorry
