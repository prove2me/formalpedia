-- Prove2me | Theorems.hex_57.hex_7e.Thm_P2M_GlobalTheory_UMin_CrdUniq_exists_spMap__ba20a39ec7a8
-- name    : P2M_GlobalTheory_UMin_CrdUniq_exists_spMap__ba20a39ec7a8
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T09:25:26.86192+00:00
-- url     : https://prove2.me/theorems/577ec5e2-a359-566e-a3dd-88df43f97b4d
-- title:
--   P2 M Global Theory UMin Crd Uniq exists sp Map  ba20a39ec7a8: P2 M Global Theory UMin Crd Uniq exists sp Map  ba20a39ec7a8
-- statement:
--   The P2 M Global Theory UMin Crd Uniq exists sp Map  ba20a39ec7a8 construction uses the P2 M Global Theory UMin Crd Uniq exists sp Map  ba20a39ec7a8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveHomogeneousCoordsFieldDetermineDescend.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveHomogeneousCoordsFieldDetermineDescend.lean#L18-L19

import Mathlib
import Definitions.hex_24.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SymTupOne
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_80.hex_22.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_MinSt2
import Definitions.hex_e4.hex_05.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_ExistsTwoPoints
import Definitions.hex_61.hex_27.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ProjectiveRepresentationPullbackCoordinates
import Definitions.hex_41.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SecCoordBcScaleUnique
import Definitions.hex_ea.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSecCoordOfSubsingletonPic
import Definitions.hex_e8.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveHomogeneousCoordsFieldDetermineDescend
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZH GlobalTheory.UMin GlobalTheory.UPoinc GlobalTheory.Ex.OneGen
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.UMin GlobalTheory.UMin.CrdUniq

theorem P2M_GlobalTheory_UMin_CrdUniq_exists_spMap__ba20a39ec7a8 {A B : Type} [CommRing A] [CommRing B] (f : Sp B ⟶ Sp A) : ∃ c : A →+* B, spMap c = f := by sorry

alias «GlobalTheory».«UMin».«CrdUniq».«exists_spMap'» := P2M_GlobalTheory_UMin_CrdUniq_exists_spMap__ba20a39ec7a8
