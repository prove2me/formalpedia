-- Prove2me | Theorems.hex_50.hex_b7.Thm_GlobalTheory_CompanionTheory_SatakeBessel_dg_comm
-- name    : GlobalTheory.CompanionTheory.SatakeBessel.dg_comm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T15:52:00.287765+00:00
-- url     : https://prove2.me/theorems/50b72f44-667b-5cae-b2f3-1f3ed76edced
-- title:
--   Satake Bessel: dg comm
-- statement:
--   The Satake Bessel construction uses the dg comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUnitOfOneAdd.lean#L41-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUnitOfOneAdd.lean#L41-L42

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
variable {F : Type} [Field F] {n : ℕ}

theorem GlobalTheory.CompanionTheory.SatakeBessel.dg_comm (i₀ : Fin n) (s t : Fˣ) : dg i₀ s * dg i₀ t = dg i₀ t * dg i₀ s := by sorry
