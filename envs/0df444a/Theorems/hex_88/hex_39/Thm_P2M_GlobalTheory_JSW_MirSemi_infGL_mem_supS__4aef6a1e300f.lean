-- Prove2me | Theorems.hex_88.hex_39.Thm_P2M_GlobalTheory_JSW_MirSemi_infGL_mem_supS__4aef6a1e300f
-- name    : P2M_GlobalTheory_JSW_MirSemi_infGL_mem_supS__4aef6a1e300f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T05:44:23.329694+00:00
-- url     : https://prove2.me/theorems/8839862f-5d15-5a40-9710-f8aea8578e5d
-- title:
--   P2 M Global Theory JSW Mir Semi inf GL mem sup S  4aef6a1e300f: P2 M Global Theory JSW Mir Semi inf GL mem sup S  4aef6a1e300f
-- statement:
--   The P2 M Global Theory JSW Mir Semi inf GL mem sup S  4aef6a1e300f construction uses the P2 M Global Theory JSW Mir Semi inf GL mem sup S  4aef6a1e300f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WhittakerRelationPassesToSemiLocalSpan.lean#L30-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WhittakerRelationPassesToSemiLocalSpan.lean#L30-L36

import Mathlib
import Definitions.hex_30.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerInfMemLocSpan
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_65.hex_e6.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Injective
import Definitions.hex_b5.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicGLComplementarySupportsCommuteStatement
import Definitions.hex_61.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormModerateGrowthCompactStatement
import Definitions.hex_99.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlobalWhittakerCoefficientLinearArchimedeanKerneStatement
import Definitions.hex_f7.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WhittakerRelationPassesToSemiLocalSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep Formalism.UG GlobalTheory.LFun Matrix MeasureTheory
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.MirSemi
open GlobalTheory.JSW

theorem P2M_GlobalTheory_JSW_MirSemi_infGL_mem_supS__4aef6a1e300f {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ} (S : Finset (HeightOneSpectrum (𝓞 E)))
    (y : GL (Fin a) (Cinf E)) : infGL E a y ∈ supS E a S := by sorry

alias «GlobalTheory».«JSW».«MirSemi».«infGL_mem_supS'» := P2M_GlobalTheory_JSW_MirSemi_infGL_mem_supS__4aef6a1e300f
