-- Prove2me | Theorems.hex_a8.hex_41.Thm_GlobalTheory_ThK_EvLawB_mul_vecMulVec_eq
-- name    : GlobalTheory.ThK.EvLawB.mul_vecMulVec_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T11:37:35.963379+00:00
-- url     : https://prove2.me/theorems/a8416c1c-ce2f-5667-aa16-5e4324880cb9
-- title:
--   Ev Law B: mul vec Mul Vec eq
-- statement:
--   The Ev Law B construction uses the mul vec Mul Vec eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBLeviTorusEvaluation.lean#L25-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBLeviTorusEvaluation.lean#L25-L29

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_2a.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaEvaluationZeroConeStatement
import Definitions.hex_1a.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneSecondVariableStatement
import Definitions.hex_ce.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneFirstVariableStatement
import Definitions.hex_3f.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGoodSchrodingerModelStatement
import Definitions.hex_c8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharactersRestrictionEta
import Definitions.hex_a3.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBTripleEvaluationCompatibleStatement
import Definitions.hex_ad.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairPlaneDescentStatement
import Definitions.hex_75.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLeviTorusEvaluation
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.EvLawB

theorem GlobalTheory.ThK.EvLawB.mul_vecMulVec_eq {R : Type} [CommRing R] {k l p : ℕ} (A : Matrix (Fin k) (Fin l) R) (y : Fin l → R) (w : Fin p → R) :
    A * Matrix.vecMulVec y w = Matrix.vecMulVec (A *ᵥ y) w := by sorry
