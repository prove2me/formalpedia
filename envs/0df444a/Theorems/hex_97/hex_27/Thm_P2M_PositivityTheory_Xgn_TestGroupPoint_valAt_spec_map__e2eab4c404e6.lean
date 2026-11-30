-- Prove2me | Theorems.hex_97.hex_27.Thm_P2M_PositivityTheory_Xgn_TestGroupPoint_valAt_spec_map__e2eab4c404e6
-- name    : P2M_PositivityTheory_Xgn_TestGroupPoint_valAt_spec_map__e2eab4c404e6
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:47:42.883877+00:00
-- url     : https://prove2.me/theorems/9727efcf-7753-543e-928a-e6c18a507e23
-- title:
--   P2 M Positivity Theory Xgn Test Group Point val At spec map  e2eab4c404e6: P2 M Positivity Theory Xgn Test Group Point val At spec map  e2eab4c404e6
-- statement:
--   The P2 M Positivity Theory Xgn Test Group Point val At spec map  e2eab4c404e6 construction uses the P2 M Positivity Theory Xgn Test Group Point val At spec map  e2eab4c404e6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ValAtSpecMap.lean#L205-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ValAtSpecMap.lean#L205-L216

import Mathlib
import Definitions.hex_af.hex_cd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_IsDerAt0
import Definitions.hex_81.hex_ef.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ExtTensor
import Definitions.hex_25.hex_07.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatBcTors
import Definitions.hex_e0.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueTangentDualNumberStatement
import Definitions.hex_1b.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsDenominatorRegular
import Definitions.hex_6a.hex_20.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ValAtSpecMap
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.Num.FamEx
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TestGroupPoint

theorem P2M_PositivityTheory_Xgn_TestGroupPoint_valAt_spec_map__e2eab4c404e6 {B C : Type} [CommRing B] [CommRing C] {X : Scheme.{0}} (ψ : B →+* C)
    (y : Spec (CommRingCat.of B) ⟶ X) (s : Γ(X, ⊤)) :
    valAt (Spec.map (CommRingCat.ofHom ψ) ≫ y) ⊤ le_top s = ψ (valAt y ⊤ le_top s) := by sorry

alias «PositivityTheory».«Xgn».«TestGroupPoint».«valAt_spec_map'» := P2M_PositivityTheory_Xgn_TestGroupPoint_valAt_spec_map__e2eab4c404e6
