-- Prove2me | Theorems.hex_d2.hex_f0.Thm_GlobalTheory_JSW_MirSemi_whit_infGL_growth
-- name    : GlobalTheory.JSW.MirSemi.whit_infGL_growth
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T03:11:07.331195+00:00
-- url     : https://prove2.me/theorems/d2f0e6a4-2526-5943-804c-02e363cb1da7
-- title:
--   Mir Semi: whit inf GL growth
-- statement:
--   The Mir Semi construction uses the whit inf GL growth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCuspFormSemiLocalWhittakerSpace.lean#L42-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCuspFormSemiLocalWhittakerSpace.lean#L42-L93

import Mathlib
import Definitions.hex_30.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerInfMemLocSpan
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_65.hex_e6.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Injective
import Definitions.hex_bf.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NAInterSupSSubset
import Definitions.hex_5d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermAutomorphicFormIntegral
import Definitions.hex_61.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormModerateGrowthCompactStatement
import Definitions.hex_99.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlobalWhittakerCoefficientLinearArchimedeanKerneStatement
import Definitions.hex_41.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanKernelSpanCuspFormRightInvariantOpenStatement
import Definitions.hex_2b.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCuspFormSemiLocalWhittakerSpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep Formalism.UG GlobalTheory.LFun Matrix MeasureTheory Topology
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.MirSemi
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GlobalTheory.JSW
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.JSW.MirSemi.whit_infGL_growth {F : GA E a → ℂ} (hc : Continuous F)
    (hg : ∀ K : Set (GA E a), IsCompact K → ∃ (C : ℝ) (N : ℕ), ∀ g ∈ K, ∀ y : GL (Fin a) (Cinf E),
      ‖F (g * infGL E a y)‖ ≤ C * height y ^ N) (g : GA E a) :
    Continuous (fun y : GL (Fin a) (Cinf E) => whit F (g * infGL E a y)) ∧
      ∃ (C : ℝ) (N : ℕ), ∀ y, ‖whit F (g * infGL E a y)‖ ≤ C * height y ^ N := by sorry
