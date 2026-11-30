-- Prove2me | Theorems.hex_af.hex_7b.Thm_GlobalTheory_CompanionTheory_Jp_AltPf_map_nU
-- name    : GlobalTheory.CompanionTheory.Jp.AltPf.map_nU
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:54:19.32218+00:00
-- url     : https://prove2.me/theorems/af7b02eb-e32c-5d1b-83e0-4d5363308280
-- title:
--   Alt Pf: map n U
-- statement:
--   The Alt Pf construction uses the map n U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlternativeLocalComputationOfComponents.lean#L27-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlternativeLocalComputationOfComponents.lean#L27-L32

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_e8.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlternativeLocalComputationOfComponents
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp
open GlobalTheory.CompanionTheory.Jp.AltPf
variable {n : ℕ}
variable {R : Type} [CommRing R]

theorem GlobalTheory.CompanionTheory.Jp.AltPf.map_nU {S : Type} [CommRing S] (f : R →+* S) (y : Matrix (Fin n) (Fin n) R) :
    Matrix.GeneralLinearGroup.map f (nU y) = nU (y.map f) := by sorry
