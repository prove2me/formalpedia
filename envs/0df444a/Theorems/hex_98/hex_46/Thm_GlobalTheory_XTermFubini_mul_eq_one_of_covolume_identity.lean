-- Prove2me | Theorems.hex_98.hex_46.Thm_GlobalTheory_XTermFubini_mul_eq_one_of_covolume_identity
-- name    : GlobalTheory.XTermFubini.mul_eq_one_of_covolume_identity
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T12:46:49.37651+00:00
-- url     : https://prove2.me/theorems/98460994-e83f-5e0d-922f-e608b3d72869
-- title:
--   XTerm Fubini: mul eq one of covolume identity
-- statement:
--   The XTerm Fubini construction uses the mul eq one of covolume identity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAHaarIntegralFormula.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAHaarIntegralFormula.lean#L19-L24

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_f5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAHaarUnfoldingMeasure
import Definitions.hex_a4.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviMapContinuous
import Definitions.hex_54.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingExistsDoublingConfigurationStatement
import Definitions.hex_a0.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingEigenIntertwinerTripleCompatibleStatement
import Definitions.hex_be.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingEigenIntertwinerUnramifiedStatement
import Definitions.hex_60.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingConfigurationLeviIntegralStatement
import Definitions.hex_3f.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerCompactStatement
import Definitions.hex_84.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAHaarIntegralFormula
import Theorems.hex_0f.hex_a4.Thm_GlobalTheory_GlEmbed_hQ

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
open GlobalTheory GlobalTheory.XTermFubini

theorem GlobalTheory.XTermFubini.mul_eq_one_of_covolume_identity (ν ν' P R Q T : ℂ) (hQ : Q ≠ 0) (hν : ν' = ν) (hR : R * Q = 1) :
    ν * P * T = P * Q * (ν' * R * T) := by sorry
