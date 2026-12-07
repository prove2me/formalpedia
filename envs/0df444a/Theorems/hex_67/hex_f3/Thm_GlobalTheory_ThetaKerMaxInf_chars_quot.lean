-- Prove2me | Theorems.hex_67.hex_f3.Thm_GlobalTheory_ThetaKerMaxInf_chars_quot
-- name    : GlobalTheory.ThetaKerMaxInf.chars_quot
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:26:27.613975+00:00
-- url     : https://prove2.me/theorems/67f39813-9ffc-58c5-b765-7472d57308bb
-- title:
--   Theta Ker Max Inf: chars quot
-- statement:
--   The Theta Ker Max Inf construction uses the chars quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProperThetaSubmoduleInKernel.lean#L130-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProperThetaSubmoduleInKernel.lean#L130-L142

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_27.hex_c3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityReal_e92bbcc59ed05d18
import Definitions.hex_8a.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PureLApply
import Definitions.hex_71.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairThetaIdentityStatement
import Definitions.hex_94.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLinePolynomialEquivarianceStatement
import Definitions.hex_ab.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProperThetaSubmoduleInKernel
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ThetaKerMaxInf

theorem GlobalTheory.ThetaKerMaxInf.chars_quot {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {B : Base F E} {a a' : ℕ} {X : Chars F E} (h : X.IsGood B a a') :
    ResEtaPow (Units.map (algebraMap F (AF F)).toMonoidHom).range (X.β / X.α) (a + a') ∧
      IsHecke F E (X.β / X.α) := by sorry
