-- Prove2me | Theorems.hex_97.hex_29.Thm_GlobalTheory_CompanionTheory_Satake_recursion_scaled
-- name    : GlobalTheory.CompanionTheory.Satake.recursion_scaled
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T15:53:52.155808+00:00
-- url     : https://prove2.me/theorems/972987de-455e-4c40-a7d0-0c0a0425010f
-- title:
--   Satake: recursion scaled
-- statement:
--   The Satake construction uses the recursion scaled property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TendstoZeroOfSumSqLe.lean#L27-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TendstoZeroOfSumSqLe.lean#L27-L50

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_5a.hex_a2.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsBisTer
import Definitions.hex_f3.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TendstoZeroOfSumSqLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa
  GroundTheory.Automorphic.Spherical PositivityTheory.JacquetShalikaLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Satake

theorem GlobalTheory.CompanionTheory.Satake.recursion_scaled {n : ℕ} (s : ℂ) (hs : s ≠ 0) (z : Fin n → ℂ) (h : ℕ → ℂ) (j : ℕ)
    (hrec : ∑ r ∈ Finset.range (j + 1), (-1) ^ r *
      (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r, ∏ i ∈ S, z i) * h (j - r) = 0) :
    ∑ r ∈ Finset.range (j + 1), (-1) ^ r *
      (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r, ∏ i ∈ S, z i / s) *
        (h (j - r) / s ^ (j - r)) = 0 := by sorry
