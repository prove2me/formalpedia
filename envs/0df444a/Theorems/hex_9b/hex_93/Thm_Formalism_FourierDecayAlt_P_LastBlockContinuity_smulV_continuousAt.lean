-- Prove2me | Theorems.hex_9b.hex_93.Thm_Formalism_FourierDecayAlt_P_LastBlockContinuity_smulV_continuousAt
-- name    : Formalism.FourierDecayAlt.P.LastBlockContinuity.smulV_continuousAt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T18:11:56.933019+00:00
-- url     : https://prove2.me/theorems/9b937f3b-a6c2-5f9e-a6ca-9726e2e07879
-- title:
--   Last Block Continuity: smul V continuous At
-- statement:
--   The Last Block Continuity construction uses the smul V continuous At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OmLongContinuousOn.lean#L261-L279
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OmLongContinuousOn.lean#L261-L279

import Definitions.hex_a6.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KloostermanDensityOfParts
import Definitions.hex_34.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixOneZero
import Definitions.hex_ba.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBTAsm
import Definitions.hex_14.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ThetaCompactSupport
import Definitions.hex_82.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyContinuousOn
import Definitions.hex_1c.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OmLongContinuousOn
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LastBlockContinuity
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem Formalism.FourierDecayAlt.P.LastBlockContinuity.smulV_continuousAt (P : M.Par) (p : KB.Pl P Wp Wq) (F : B.Mat P.k P.r → (Wq →L[ℂ] Wp))
    (hF : KB.CptCoef p.T.base F) (h : C.LPt) (hh : ∀ b ∈ h, 1 ≤ b.1 ∧ b.2 ≠ 0) (m : ℕ) (hm : 1 ≤ m)
    (hsz : D.ptSize h + m = P.r + 1) (f : ℂ → ℝ) (A : Wp →L[ℂ] Wp) (c0 : ℂ) (hc0 : c0 ≠ 0)
    (hf : 0 < D.ptG (Tz P.k P.r p.T.base.z * Tz P.k P.r p.T.base.z') P.r (h ++ [(m, c0)]) → ContinuousAt f c0) :
    ContinuousAt (fun c : ℂ => ((f c : ℝ) : ℂ) • A.comp (p.V F (h ++ [(m, c)]))) c0 := by sorry
