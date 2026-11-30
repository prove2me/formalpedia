-- Prove2me | Theorems.hex_9a.hex_1f.Thm_GlobalTheory_CompanionTheory_SatakeBessel_det_dg
-- name    : GlobalTheory.CompanionTheory.SatakeBessel.det_dg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T15:51:59.614624+00:00
-- url     : https://prove2.me/theorems/9a1fd3ee-1857-593b-8e54-0440d2e676eb
-- title:
--   Satake Bessel: det dg
-- statement:
--   The Satake Bessel construction uses the det dg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUnitOfOneAdd.lean#L47-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUnitOfOneAdd.lean#L47-L51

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

theorem GlobalTheory.CompanionTheory.SatakeBessel.det_dg (i₀ : Fin n) (s : Fˣ) :
    ((dg i₀ s : GL (Fin n) F) : Matrix (Fin n) (Fin n) F).det = s := by sorry
