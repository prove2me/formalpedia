-- Prove2me | Theorems.hex_7e.hex_57.Thm_GlobalTheory_ConeSmallLawC_absE_cpow_mul
-- name    : GlobalTheory.ConeSmallLawC.absE_cpow_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T12:14:03.49418+00:00
-- url     : https://prove2.me/theorems/7e57978a-ae74-5dd7-a61d-8f478f2f69cd
-- title:
--   Cone Small Law C: abs E cpow mul
-- statement:
--   The Cone Small Law C construction uses the abs E cpow mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EisensteinHaarStabilizerIntegral.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EisensteinHaarStabilizerIntegral.lean#L18-L22

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_10.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBEigenIntegralHaar
import Definitions.hex_ea.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinHaarStabilizerIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ConeSmallLawC
open GlobalTheory.ConeSmallLaw

theorem GlobalTheory.ConeSmallLawC.absE_cpow_mul {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (x y : (AE F E)ˣ) (z : ℂ) :
    ((absE F E (x * y) : ℝ) : ℂ) ^ z = ((absE F E x : ℝ) : ℂ) ^ z * ((absE F E y : ℝ) : ℂ) ^ z := by sorry
