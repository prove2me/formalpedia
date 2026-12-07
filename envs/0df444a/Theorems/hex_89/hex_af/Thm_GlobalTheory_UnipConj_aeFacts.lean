-- Prove2me | Theorems.hex_89.hex_af.Thm_GlobalTheory_UnipConj_aeFacts
-- name    : GlobalTheory.UnipConj.aeFacts
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:06:24.883364+00:00
-- url     : https://prove2.me/theorems/89af729a-4982-5e10-b528-159d2c7b6381
-- title:
--   Unip Conj: ae Facts
-- statement:
--   The Unip Conj construction uses the ae Facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviConjugationHaar.lean#L21-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviConjugationHaar.lean#L21-L28

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_92.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemImLine
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_58.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCoordinatesInverse
import Definitions.hex_a0.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingExistsDoublingConfiguration
import Definitions.hex_54.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientMeasureFubiniLocallyCompactStatement
import Definitions.hex_cc.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicAutomorphismMeasureScalingStatement
import Definitions.hex_08.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImaginaryLineMeasureScalingStatement
import Definitions.hex_17.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviNormalizesUnipotentRadicalStatement
import Definitions.hex_f8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCoordinateLeviConjugationStatement
import Definitions.hex_97.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCoordinateAdditiveAltBis
import Definitions.hex_9f.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalCoordinateHomeomorphStatement
import Definitions.hex_d6.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviConjugationHaar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)

theorem GlobalTheory.UnipConj.aeFacts (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] :
    IsTopologicalRing (AE F E) ∧ LocallyCompactSpace (AE F E) ∧ SecondCountableTopology (AE F E) ∧ T2Space (AE F E) := by sorry
