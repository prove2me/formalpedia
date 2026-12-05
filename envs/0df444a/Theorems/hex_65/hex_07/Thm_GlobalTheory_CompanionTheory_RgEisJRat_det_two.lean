-- Prove2me | Theorems.hex_65.hex_07.Thm_GlobalTheory_CompanionTheory_RgEisJRat_det_two
-- name    : GlobalTheory.CompanionTheory.RgEisJRat.det_two
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T22:48:40.173615+00:00
-- url     : https://prove2.me/theorems/65077fb6-639c-505d-b0b3-072bac2ecb4e
-- title:
--   Rg Eis JRat: det two
-- statement:
--   The Rg Eis JRat construction uses the det two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MapScalarVal.lean#L45-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MapScalarVal.lean#L45-L57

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

theorem GlobalTheory.CompanionTheory.RgEisJRat.det_two (i : ι) (hi : ∀ x, x = i) (M : Matrix (ι ⊕ ι) (ι ⊕ ι) R) :
    M.det = M (Sum.inl i) (Sum.inl i) * M (Sum.inr i) (Sum.inr i) -
      M (Sum.inl i) (Sum.inr i) * M (Sum.inr i) (Sum.inl i) := by sorry
