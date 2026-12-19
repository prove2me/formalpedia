-- Prove2me | Theorems.hex_50.hex_61.Thm_P2M_UpperTheory_Esk_GoodOperatorConjugation_det_conj__2add70db15b9
-- name    : P2M_UpperTheory_Esk_GoodOperatorConjugation_det_conj__2add70db15b9
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T15:44:44.497698+00:00
-- url     : https://prove2.me/theorems/506157c5-5e5d-5b86-a8fb-9bb31a07aaf0
-- title:
--   P2 M Upper Theory Esk Good Operator Conjugation det conj  2add70db15b9: P2 M Upper Theory Esk Good Operator Conjugation det conj  2add70db15b9
-- statement:
--   The P2 M Upper Theory Esk Good Operator Conjugation det conj  2add70db15b9 construction uses the P2 M Upper Theory Esk Good Operator Conjugation det conj  2add70db15b9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/RealArchimedeanBounds/DGoodP.lean#L46-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/RealArchimedeanBounds/DGoodP.lean#L46-L48

import Definitions.hex_e9.hex_12.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_RealArchimedeanBounds_ATrans
import Definitions.hex_94.hex_e0.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_RealArchimedeanBounds_DGoodP
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_98.hex_c6.Thm_GlobalTheory_GLp_ParInd_InQ_det
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Base UpperTheory.V.Sd UpperTheory.V.Sd.Wc
open scoped Matrix NNReal
open UpperTheory UpperTheory.Esk UpperTheory.Esk.GoodOperatorConjugation
variable {F : Type} [Field F] [NumberField F]

theorem P2M_UpperTheory_Esk_GoodOperatorConjugation_det_conj__2add70db15b9 {R : Type} [CommRing R] (X : GL (Fin 2) R) (T : Matrix (Fin 2) (Fin 2) R) :
    Matrix.det (((X⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) * T * (X : Matrix (Fin 2) (Fin 2) R)) = Matrix.det T := by sorry

alias «UpperTheory».«Esk».«GoodOperatorConjugation».«det_conj'» := P2M_UpperTheory_Esk_GoodOperatorConjugation_det_conj__2add70db15b9
