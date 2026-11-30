-- Prove2me | Theorems.hex_db.hex_1b.Thm_P2M_GlobalTheory_FerrandPush_surjective_toSpec__comp_bc8b742cbf6b
-- name    : P2M_GlobalTheory_FerrandPush_surjective_toSpec__comp_bc8b742cbf6b
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:29:11.058548+00:00
-- url     : https://prove2.me/theorems/db1bab94-f150-5f21-8439-bc450f308325
-- title:
--   P2 M Global Theory Ferrand Push surjective to Spec  comp bc8b742cbf6b: P2 M Global Theory Ferrand Push surjective to Spec  comp bc8b742cbf6b
-- statement:
--   The P2 M Global Theory Ferrand Push surjective to Spec  comp bc8b742cbf6b construction uses the P2 M Global Theory Ferrand Push surjective to Spec  comp bc8b742cbf6b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPushoutData.lean#L28-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPushoutData.lean#L28-L42

import Mathlib
import Definitions.hex_ae.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSchemeOfThickenings
import Definitions.hex_f3.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreimageUpOpen
import Definitions.hex_00.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlueToLocallyDirectedColimitOfBasisStatement
import Definitions.hex_45.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedImmersionSurjectivePreimageStatement
import Definitions.hex_9c.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyDirectedOfBasisStatement
import Definitions.hex_7d.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenImmersionSpecMapOfThickeningStatement
import Definitions.hex_10.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackConeFstSndRingNilpotentStatement
import Definitions.hex_3b.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResSurjectiveNilpotentKerStatement
import Definitions.hex_85.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGoodMemStatement
import Definitions.hex_e6.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FerrandPushoutGoodBasicOpenStatement
import Definitions.hex_ea.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocalizationAwayFibStatement
import Definitions.hex_85.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppEqOfFactorStatement
import Definitions.hex_2b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPushoutData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
noncomputable section
open GlobalTheory GlobalTheory.FerrandPush
set_option backward.isDefEq.respectTransparency false

theorem P2M_GlobalTheory_FerrandPush_surjective_toSpec__comp_bc8b742cbf6b {X : Scheme.{0}} (O : X.Opens) (hO : IsAffineOpen O)
    {A : CommRingCat.{0}} (q : A ⟶ Γ(X, O)) (h : Function.Surjective q.hom)
    (h' : IsNilpotent (RingHom.ker q.hom)) : Surjective (O.toSpecΓ ≫ Spec.map q) := by sorry

alias «GlobalTheory».«FerrandPush».«surjective_toSpecΓ_comp» := P2M_GlobalTheory_FerrandPush_surjective_toSpec__comp_bc8b742cbf6b
