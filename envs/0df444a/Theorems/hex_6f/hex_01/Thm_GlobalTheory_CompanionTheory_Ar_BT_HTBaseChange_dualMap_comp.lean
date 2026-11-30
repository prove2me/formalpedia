-- Prove2me | Theorems.hex_6f.hex_01.Thm_GlobalTheory_CompanionTheory_Ar_BT_HTBaseChange_dualMap_comp
-- name    : GlobalTheory.CompanionTheory.Ar.BT.HTBaseChange.dualMap_comp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:08:11.309747+00:00
-- url     : https://prove2.me/theorems/6f01df7f-9a1d-4fdd-b1e9-2dc7a88553b3
-- title:
--   HTBase Change: dual Map comp
-- statement:
--   The HTBase Change construction uses the dual Map comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeTateFunctionalBaseChange.lean#L36-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeTateFunctionalBaseChange.lean#L36-L38

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_cc.hex_7f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HasValues
import Definitions.hex_33.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CharacterSectionTangentFunctionalStatement
import Definitions.hex_e0.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueTangentDualNumberStatement
import Definitions.hex_a8.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateFunctionalBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.HTBaseChange

theorem GlobalTheory.CompanionTheory.Ar.BT.HTBaseChange.dualMap_comp {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C) :
    (dualMap g).comp (dualMap f) = dualMap (g.comp f) := by sorry
