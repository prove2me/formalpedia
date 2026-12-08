-- Prove2me | Theorems.hex_d9.hex_85.Thm_GlobalTheory_ConeExch_sfinite_of_finite
-- name    : GlobalTheory.ConeExch.sfinite_of_finite
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T03:21:14.091552+00:00
-- url     : https://prove2.me/theorems/d9858594-a68a-5f8a-9783-dbdbf7840152
-- title:
--   Cone Exch: sfinite of finite
-- statement:
--   The Cone Exch construction uses the sfinite of finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAStabilizerIntegralConverges.lean#L64-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAStabilizerIntegralConverges.lean#L64-L64

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ee.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOfMemSchA
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_88.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleTop
import Definitions.hex_e9.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralBoundLtTop
import Definitions.hex_a2.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAEvaluationStabilizerVanishingStatement
import Definitions.hex_50.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegral
import Definitions.hex_2b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteParts
import Definitions.hex_62.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerIntegralConverges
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
open GlobalTheory GlobalTheory.ConeExch

theorem GlobalTheory.ConeExch.sfinite_of_finite {A : Type} [MeasurableSpace A] (μ : Measure A) [IsFiniteMeasure μ] : SFinite μ := by sorry
