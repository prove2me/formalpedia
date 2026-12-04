-- Prove2me | Theorems.hex_aa.hex_cb.Thm_P2M_GlobalTheory_JSW_MirSemi_mul_mem_supS__727a96833416
-- name    : P2M_GlobalTheory_JSW_MirSemi_mul_mem_supS__727a96833416
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T05:40:10.246006+00:00
-- url     : https://prove2.me/theorems/aacb601d-4b7a-535a-af98-4daa6697b094
-- title:
--   P2 M Global Theory JSW Mir Semi mul mem sup S  727a96833416: P2 M Global Theory JSW Mir Semi mul mem sup S  727a96833416
-- statement:
--   The P2 M Global Theory JSW Mir Semi mul mem sup S  727a96833416 construction uses the P2 M Global Theory JSW Mir Semi mul mem sup S  727a96833416 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WhittakerRelationPassesToSemiLocalSpan.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WhittakerRelationPassesToSemiLocalSpan.lean#L25-L28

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

theorem P2M_GlobalTheory_JSW_MirSemi_mul_mem_supS__727a96833416 {E : Type} [Field E] [NumberField E] {a : ℕ} {S : Finset (HeightOneSpectrum (𝓞 E))}
    {x h : GA E a} (hx : x ∈ supS E a S) (hh : h ∈ supS E a S) : x * h ∈ supS E a S := by sorry

alias «GlobalTheory».«JSW».«MirSemi».«mul_mem_supS'» := P2M_GlobalTheory_JSW_MirSemi_mul_mem_supS__727a96833416
