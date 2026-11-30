-- Prove2me | Theorems.hex_c6.hex_cb.Thm_GlobalTheory_CompanionTheory_SatakeBessel_bessel
-- name    : GlobalTheory.CompanionTheory.SatakeBessel.bessel
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T15:51:59.579356+00:00
-- url     : https://prove2.me/theorems/c6cbb5c1-96c3-52d7-8ee7-b1e35201ec97
-- title:
--   Satake Bessel: bessel
-- statement:
--   The Satake Bessel construction uses the bessel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUnitOfOneAdd.lean#L12-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUnitOfOneAdd.lean#L12-L33

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_d9.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnitOfOneAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa
  GroundTheory.Automorphic.Spherical PositivityTheory.JacquetShalikaLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatakeBessel

theorem GlobalTheory.CompanionTheory.SatakeBessel.bessel {V : Type} [AddCommGroup V] [Module ℂ V] (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hpsd : ∀ u, 0 ≤ (B u u).re) (v : V) (w : ℕ → V)
    (h1 : ∀ j, B v (w j) = B (w j) (w j)) (h2 : ∀ j, B (w j) v = B (w j) (w j))
    (h3 : ∀ i j, i ≠ j → B (w i) (w j) = 0) (T : ℕ) :
    ∑ j ∈ Finset.range T, (B (w j) (w j)).re ≤ (B v v).re := by sorry
