-- Prove2me | Theorems.hex_82.hex_30.Thm_GlobalTheory_HL_CoordDatum_transport
-- name    : GlobalTheory.HL.CoordDatum.transport
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T05:25:57.329988+00:00
-- url     : https://prove2.me/theorems/8230cce5-afca-4e44-8bbe-9fbf0399d0f8
-- title:
--   Coord Datum: transport
-- statement:
--   The Coord Datum construction uses the transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HermitianFramePairCoordinatesTransportInnerData.lean#L581-L602
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HermitianFramePairCoordinatesTransportInnerData.lean#L581-L602

import Mathlib
import Definitions.hex_d8.hex_5a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsTermOver
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_5b.hex_88.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GgNone
import Definitions.hex_9a.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFramePairCoordinatesTransportInnerData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc GlobalTheory.HL
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.CoordDatum
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : HermSp M V} {r k : ℕ}
variable {P : LocNG.FPair H r} {S : Frames M.L r k} (c : Coord P S)
open ValuativeRel
open scoped Pointwise ENNReal Classical
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : _root_.Formalism.MainNotions.S.Loc.Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : _root_.Formalism.MainNotions.S.Loc.HermSp M V} {r k : ℕ}
variable {P : _root_.Formalism.MainNotions.S.LocNG.FPair H r} {S : _root_.GlobalTheory.HL.Frames M.L r k}
  (c : _root_.GlobalTheory.HL.Coord P S)

theorem GlobalTheory.HL.CoordDatum.transport : ∀ {F : Type} [Field F] [ValuativeRel F]
    [TopologicalSpace F] {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E]
    [MeasurableSpace E] (M : _root_.Formalism.MainNotions.S.Loc.Model F E), M.OK → ∀ {V : Type} [AddCommGroup V] [Module E V]
    (H : _root_.Formalism.MainNotions.S.Loc.HermSp M V) (r k : ℕ) (P : _root_.Formalism.MainNotions.S.LocNG.FPair H r), ∀ (S : _root_.GlobalTheory.HL.Frames M.L r k)
    (c : _root_.GlobalTheory.HL.Coord P S), Function.Injective c.dat ∧
    (∀ g ∈ P.UW0, ∀ d d', _root_.Formalism.MainNotions.S.LocNG.Datum.Moves g d d' ↔
      c.grp g • c.dat d = c.dat d') ∧
    (∀ d d', _root_.Formalism.MainNotions.S.LocNG.Datum.Rel d d' ↔
      ∃ h ∈ S.H0, h • c.dat d = c.dat d') ∧
    (∀ d g, g ∈ _root_.Formalism.MainNotions.S.LocNG.Datum.Stab d ↔ c.grp g ∈
      S.H0 ⊓ MulAction.stabilizer S.GLV (c.dat d)) ∧
    ∀ d0 d, _root_.Formalism.MainNotions.S.LocNG.Datum.wt d0 d = _root_.GlobalTheory.HL.invVol
      (S.H0 ⊓ MulAction.stabilizer S.GLV (c.dat d0))
      (S.H0 ⊓ MulAction.stabilizer S.GLV (c.dat d)) := by sorry
