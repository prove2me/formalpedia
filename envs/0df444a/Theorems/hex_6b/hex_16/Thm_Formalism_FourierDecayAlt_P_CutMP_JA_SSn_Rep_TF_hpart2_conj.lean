-- Prove2me | Theorems.hex_6b.hex_16.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_TF_hpart2_conj
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.TF.hpart2_conj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T16:08:04.860383+00:00
-- url     : https://prove2.me/theorems/6b166168-65a6-54ba-a8bb-f9b5f21400d1
-- title:
--   TF: hpart2 conj
-- statement:
--   The TF construction uses the hpart2 conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASSnRepThtFacts.lean#L323-L325
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASSnRepThtFacts.lean#L323-L325

import Definitions.hex_84.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepCut
import Definitions.hex_b3.hex_92.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsFrameTwo
import Definitions.hex_a7.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_TypeNormMeas_TC
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_33.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepThtFacts
import Theorems.hex_98.hex_15.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_hpart2_conj
import Theorems.hex_90.hex_36.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_hpart2_conj
import Theorems.hex_f7.hex_49.Thm_Formalism_FourierDecayAlt_Q_TInvW_hpart2_conj
import Theorems.hex_2e.hex_b4.Thm_PI_QnHermHaar_HermitianAdjointLemmas_hpart2_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField
open scoped ComplexConjugate Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.TF
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {z : Fin (2 * r + k + 1) → ℂ} {π : B.Mat k r → (W →L[ℂ] W)}

theorem Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.TF.hpart2_conj {h : B.Mat k r} (hh : h ∈ UH (Hpk k r)) (Z : B.Mat k r) :
    hpart2 (Hpk k r) (h * Z * h⁻¹) = h * hpart2 (Hpk k r) Z * h⁻¹ := by sorry
