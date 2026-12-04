-- Prove2me | Theorems.hex_db.hex_0a.Thm_GlobalTheory_CompanionTheory_CellTop_unit_of_retract
-- name    : GlobalTheory.CompanionTheory.CellTop.unit_of_retract
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T17:00:10.428469+00:00
-- url     : https://prove2.me/theorems/db0ac952-0b6f-571b-9137-f2550c11aef2
-- title:
--   Cell Top: unit of retract
-- statement:
--   The Cell Top construction uses the unit of retract property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitOfRetract.lean#L119-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitOfRetract.lean#L119-L150

import Mathlib
import Definitions.hex_29.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_CellDefs
import Definitions.hex_64.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvFinSSOneNot
import Definitions.hex_75.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfComps
import Definitions.hex_3d.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitOfRetract
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CellTop
open scoped Matrix Topology

theorem GlobalTheory.CompanionTheory.CellTop.unit_of_retract {A T : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    [CommRing T] [TopologicalSpace T] (p : A →+* T) (s : T → A) (hp : Continuous p) (hs : Continuous s)
    (hadd : ∀ x y, s (x * y) = s x * s y) (hps : ∀ t, p (s t) = t) (hsp : ∀ a, s (p a) = s 1 * a)
    (ho : IsOpen {t : T | IsUnit t}) (hi : ContinuousOn (Ring.inverse : T → T) {t : T | IsUnit t}) :
    IsOpen {a : A | IsUnit (1 - s 1 + s 1 * a)} ∧
    ContinuousOn (fun a : A => Ring.inverse (1 - s 1 + s 1 * a)) {a : A | IsUnit (1 - s 1 + s 1 * a)} := by sorry
