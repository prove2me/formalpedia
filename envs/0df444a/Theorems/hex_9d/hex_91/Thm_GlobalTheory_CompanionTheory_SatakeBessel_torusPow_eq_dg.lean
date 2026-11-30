-- Prove2me | Theorems.hex_9d.hex_91.Thm_GlobalTheory_CompanionTheory_SatakeBessel_torusPow_eq_dg
-- name    : GlobalTheory.CompanionTheory.SatakeBessel.torusPow_eq_dg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T15:51:59.927788+00:00
-- url     : https://prove2.me/theorems/9d91eb3c-f7fa-5d0e-a845-c1680ac77d01
-- title:
--   Satake Bessel: torus Pow eq dg
-- statement:
--   The Satake Bessel construction uses the torus Pow eq dg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUnitOfOneAdd.lean#L91-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUnitOfOneAdd.lean#L91-L98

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
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}

theorem GlobalTheory.CompanionTheory.SatakeBessel.torusPow_eq_dg (i₀ : Fin n) (j : ℕ) :
    torusPow F n (Pi.single i₀ (j : ℤ)) = dg i₀ (uniformizerUnit F ^ j) := by sorry
