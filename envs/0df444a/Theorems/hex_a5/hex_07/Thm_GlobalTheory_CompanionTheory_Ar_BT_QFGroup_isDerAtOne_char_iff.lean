-- Prove2me | Theorems.hex_a5.hex_07.Thm_GlobalTheory_CompanionTheory_Ar_BT_QFGroup_isDerAtOne_char_iff
-- name    : GlobalTheory.CompanionTheory.Ar.BT.QFGroup.isDerAtOne_char_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:12:08.737612+00:00
-- url     : https://prove2.me/theorems/a507432d-f0bd-59c3-897d-add58cf8d379
-- title:
--   QFGroup: is Der At One char iff
-- statement:
--   The QFGroup construction uses the is Der At One char iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Statements/GeometryStatements/NonemptyEquivOfCardHom.lean#L24-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Statements/GeometryStatements/NonemptyEquivOfCardHom.lean#L24-L29

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_cc.hex_7f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HasValues
import Definitions.hex_96.hex_56.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_NonemptyEquivOfCardHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField

theorem GlobalTheory.CompanionTheory.Ar.BT.QFGroup.isDerAtOne_char_iff {R : Type} [CommRing R] [IsDomain R] {T : Type} [CommGroup T] (Γ : QFGroup R T)
    {S : Scheme.{0}} {G : Over S} [GrpObj G] {x : Spec (CommRingCat.of R) ⟶ S}
    (i : Γ.G.left ⟶ G.left) {L : Type} [AddCommGroup L] [Module R L] (M : LieModel G x L) (N : ℕ)
    (χ : T →* Rˣ) (w : Module.Dual R L) :
    Γ.IsDerAtOne i M N (fun t => ((χ t : Rˣ) : R)) w ↔ Γ.IsHT i M N χ w := by sorry
