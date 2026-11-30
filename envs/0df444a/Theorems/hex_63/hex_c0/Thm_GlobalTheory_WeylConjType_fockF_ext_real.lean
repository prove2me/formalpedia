-- Prove2me | Theorems.hex_63.hex_c0.Thm_GlobalTheory_WeylConjType_fockF_ext_real
-- name    : GlobalTheory.WeylConjType.fockF_ext_real
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:23:01.104065+00:00
-- url     : https://prove2.me/theorems/63c0666b-db04-5ecd-8adc-a3f6fe9cbd6f
-- title:
--   Weyl Conj Type: fock F ext real
-- statement:
--   The Weyl Conj Type construction uses the fock F ext real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsConjLinearIsometryCompactUnitaryTypeWeylMo.lean#L81-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsConjLinearIsometryCompactUnitaryTypeWeylMo.lean#L81-L84

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_01.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalizedFockFormPureTensorProperties
import Definitions.hex_9b.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntertwinerOfSameHarishChandraParamUnitaryStatement
import Definitions.hex_ea.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHarishChandraTypeDualWeylModuleFockNormStatement
import Definitions.hex_6a.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ConjCoefficientsWeylModuleRowActNormFockStatement
import Definitions.hex_da.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvariantPosDefFormEqSmulInnerOfIrreducibleStatement
import Definitions.hex_fc.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DelSqIrreducibleUnitaryStatement
import Definitions.hex_04.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsConjLinearIsometryCompactUnitaryTypeWeylMo
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.Forms Formalism.UG Matrix NumberField IsDedekindDomain
open scoped InnerProductSpace TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.WeylConjType
open MvPolynomial

theorem GlobalTheory.WeylConjType.fockF_ext_real {k : ℕ} (lam : DomWeight k) :
    star (Formalism.REAL.fockF (extremal ℂ k lam) (extremal ℂ k lam)) = Formalism.REAL.fockF (extremal ℂ k lam) (extremal ℂ k lam) ∧
    0 < (Formalism.REAL.fockF (extremal ℂ k lam) (extremal ℂ k lam)).re := by sorry
