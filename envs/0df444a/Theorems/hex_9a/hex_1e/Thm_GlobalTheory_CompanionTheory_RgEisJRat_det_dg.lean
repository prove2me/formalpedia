-- Prove2me | Theorems.hex_9a.hex_1e.Thm_GlobalTheory_CompanionTheory_RgEisJRat_det_dg
-- name    : GlobalTheory.CompanionTheory.RgEisJRat.det_dg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T23:04:38.599599+00:00
-- url     : https://prove2.me/theorems/9a1e30f6-7af2-517c-a091-4aab9ae18620
-- title:
--   Rg Eis JRat: det dg
-- statement:
--   The Rg Eis JRat construction uses the det dg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MapScalarVal.lean#L59-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MapScalarVal.lean#L59-L63

import Mathlib
import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_56.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapScalarVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open scoped NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEisJRat
open PositivityTheory.RgEis PositivityTheory.RgEis.So GroundTheory.Global
variable {R S : Type} [CommRing R] [CommRing S] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.RgEisJRat.det_dg (i : ι) (hi : ∀ x, x = i) (x : Rˣ) :
    Matrix.GeneralLinearGroup.det (dg ι x) = x := by sorry
