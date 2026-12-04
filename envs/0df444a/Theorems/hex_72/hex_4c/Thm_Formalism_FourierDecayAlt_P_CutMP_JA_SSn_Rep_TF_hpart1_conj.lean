-- Prove2me | Theorems.hex_72.hex_4c.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_TF_hpart1_conj
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.TF.hpart1_conj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T16:08:03.640817+00:00
-- url     : https://prove2.me/theorems/724c030b-2344-57c6-a77b-4b1bd76ea162
-- title:
--   TF: hpart1 conj
-- statement:
--   The TF construction uses the hpart1 conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASSnRepThtFacts.lean#L319-L321
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASSnRepThtFacts.lean#L319-L321

import Definitions.hex_84.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepCut
import Definitions.hex_b3.hex_92.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsFrameTwo
import Definitions.hex_a7.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_TypeNormMeas_TC
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_33.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepThtFacts
import Theorems.hex_7d.hex_4d.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_hpart1_conj
import Theorems.hex_63.hex_35.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_hpart1_conj
import Theorems.hex_fb.hex_23.Thm_Formalism_FourierDecayAlt_Q_TInvW_hpart1_conj
import Theorems.hex_7c.hex_65.Thm_PI_QnHermHaar_HermitianAdjointLemmas_hpart1_conj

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

theorem Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.TF.hpart1_conj {h : B.Mat k r} (hh : h ∈ UH (Hpk k r)) (Z : B.Mat k r) :
    hpart1 (Hpk k r) (h * Z * h⁻¹) = h * hpart1 (Hpk k r) Z * h⁻¹ := by sorry
