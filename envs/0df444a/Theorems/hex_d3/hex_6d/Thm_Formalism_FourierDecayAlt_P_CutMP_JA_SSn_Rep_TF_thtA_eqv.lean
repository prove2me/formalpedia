-- Prove2me | Theorems.hex_d3.hex_6d.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_TF_thtA_eqv
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.TF.thtA_eqv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T16:07:36.671429+00:00
-- url     : https://prove2.me/theorems/d36df5c2-9d3d-50bb-adcc-80235110f560
-- title:
--   TF: tht A eqv
-- statement:
--   The TF construction uses the tht A eqv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASSnRepThtFacts.lean#L623-L643
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASSnRepThtFacts.lean#L623-L643

import Definitions.hex_84.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepCut
import Definitions.hex_b3.hex_92.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsFrameTwo
import Definitions.hex_a7.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_TypeNormMeas_TC
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_33.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepThtFacts
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_3b.hex_27.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_ZOp_comp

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
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
variable [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {z z' : Fin (2 * r + k + 1) → ℂ}
  {π : B.Mat k r → (Wp →L[ℂ] Wp)} {π' : B.Mat k r → (Wq →L[ℂ] Wq)}

theorem Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.TF.thtA_eqv (hz : inWb k r z) (hT : 0 < Tz k r z) (hR : Qr.IsRepW k r z π)
    (hz' : inWb k r z') (hT' : 0 < Tz k r z') (hR' : Qr.IsRepW k r z' π')
    {F F' : Fin k → Fin (2 * r + k + 1) → ℂ} (hF : Q.IsFrameOf k r [z] F) (hF' : Q.IsFrameOf k r [z'] F')
    {h h' : B.Mat k r} (hh : h ∈ UWset k r z) (hh' : h' ∈ UWset k r z') (a a' : Fin (2 * r + k + 1) → ℂ)
    (ι : B.Mat k r) (X : Wq →L[ℂ] Wp) :
    thtA k r z z' π π' F F' (h *ᵥ a) (h' *ᵥ a') (h * ι * h'⁻¹) ((π h).comp (X.comp (π' h'⁻¹))) =
      (π h).comp ((thtA k r z z' π π' F F' a a' ι X).comp (π' h'⁻¹)) := by sorry
