-- Prove2me | Theorems.hex_bf.hex_88.Thm_GlobalTheory_ConeSmallLawC_absE_cpow_ne_zero
-- name    : GlobalTheory.ConeSmallLawC.absE_cpow_ne_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T12:14:04.485933+00:00
-- url     : https://prove2.me/theorems/bf881cab-1b4b-5cf6-8b9c-382df06a5b0e
-- title:
--   Cone Small Law C: abs E cpow ne zero
-- statement:
--   The Cone Small Law C construction uses the abs E cpow ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EisensteinHaarStabilizerIntegral.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EisensteinHaarStabilizerIntegral.lean#L24-L27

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

theorem GlobalTheory.ConeSmallLawC.absE_cpow_ne_zero {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (x : (AE F E)ˣ) (z : ℂ) : ((absE F E x : ℝ) : ℂ) ^ z ≠ 0 := by sorry
