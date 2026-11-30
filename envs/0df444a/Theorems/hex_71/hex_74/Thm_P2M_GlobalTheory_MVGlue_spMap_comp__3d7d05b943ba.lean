-- Prove2me | Theorems.hex_71.hex_74.Thm_P2M_GlobalTheory_MVGlue_spMap_comp__3d7d05b943ba
-- name    : P2M_GlobalTheory_MVGlue_spMap_comp__3d7d05b943ba
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T01:33:35.110593+00:00
-- url     : https://prove2.me/theorems/7174ae1c-10fc-408d-ad50-4ddb742e51af
-- title:
--   P2 M Global Theory MVGlue sp Map comp  3d7d05b943ba: P2 M Global Theory MVGlue sp Map comp  3d7d05b943ba
-- statement:
--   The P2 M Global Theory MVGlue sp Map comp  3d7d05b943ba construction uses the P2 M Global Theory MVGlue sp Map comp  3d7d05b943ba property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MayerVietorisExtendClassCoprimeEtaleExcision.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MayerVietorisExtendClassCoprimeEtaleExcision.lean#L11-L13

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_4c.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExcisionNbhdSelf
import Definitions.hex_35.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizationPullbackInjective
import Definitions.hex_c8.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwayCongrModOfIsCoprimeStatement
import Definitions.hex_0c.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwayMapSpanSingletonDivisibilityDescendsStatement
import Definitions.hex_5c.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MayerVietorisExtendClassCoprimeEtaleExcision
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open GlobalTheory GlobalTheory.MVGlue

theorem P2M_GlobalTheory_MVGlue_spMap_comp__3d7d05b943ba {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C) :
    spMap (g.comp f) = spMap g ≫ spMap f := by sorry

alias «GlobalTheory».«MVGlue».«spMap_comp'» := P2M_GlobalTheory_MVGlue_spMap_comp__3d7d05b943ba
