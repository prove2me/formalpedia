-- Prove2me | Theorems.hex_9e.hex_a3.Thm_Formalism_FourierDecayAlt_P_CutSE_QQA_bump_exists
-- name    : Formalism.FourierDecayAlt.P.CutSE.QQA.bump_exists
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T13:52:37.322625+00:00
-- url     : https://prove2.me/theorems/9ea316d0-35d5-50f6-ba74-869f43c1d2ee
-- title:
--   QQA: bump exists
-- statement:
--   The QQA construction uses the bump exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDSQQAdj.lean#L51-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDSQQAdj.lean#L51-L80

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Definitions.hex_ab.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDIdentSpec
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_2f.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRadAdj
import Definitions.hex_37.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSQQAdj
import Theorems.hex_64.hex_f7.Thm_Formalism_FourierDecayAlt_P_JCTx6_Pos_bump_exists

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Matrix ContDiff InnerProductSpace ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE Formalism.FourierDecayAlt.P.CutSE.QQA
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P.CutSE
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ}

theorem Formalism.FourierDecayAlt.P.CutSE.QQA.bump_exists {Kc : Set (Mx k r)} (hKc : IsCompact Kc) (hKD : Kc ⊆ Qx5.Dp k r z z') :
    ∃ (χ : Mx k r → ℝ) (O L : Set (Mx k r)), ContDiff ℝ ∞ χ ∧ IsOpen O ∧ Kc ⊆ O ∧ IsCompact L ∧
      L ⊆ Qx5.Dp k r z z' ∧ (∀ g ∈ O, χ g = 1) ∧ ∀ g, g ∉ L → χ g = 0 := by sorry
