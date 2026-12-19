-- Prove2me | Theorems.hex_c7.hex_77.Thm_GlobalTheory_HilbertThetaSeries_KMem_det_mul_det_inv
-- name    : GlobalTheory.HilbertThetaSeries.KMem.det_mul_det_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T14:48:28.980377+00:00
-- url     : https://prove2.me/theorems/c777d536-0dd9-5234-8075-6332a4b9972e
-- title:
--   KMem: det mul det inv
-- statement:
--   The KMem construction uses the det mul det inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/MaximalCompactGL2FiniteAdeleCharacterization.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/MaximalCompactGL2FiniteAdeleCharacterization.lean#L28-L30

import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Mathlib
import Definitions.hex_62.hex_c4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_MaximalCompactGL2FiniteAdeleCharacterization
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
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd GlobalTheory.HilbertThetaSeries
open scoped Matrix
open GlobalTheory GlobalTheory.HilbertThetaSeries GlobalTheory.HilbertThetaSeries.KMem
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.HilbertThetaSeries.KMem.det_mul_det_inv (g : GL (Fin 2) (Af F)) :
    (g : Matrix (Fin 2) (Fin 2) (Af F)).det * ((g⁻¹ : GL (Fin 2) (Af F)) : Matrix (Fin 2) (Fin 2) (Af F)).det = 1 := by sorry
