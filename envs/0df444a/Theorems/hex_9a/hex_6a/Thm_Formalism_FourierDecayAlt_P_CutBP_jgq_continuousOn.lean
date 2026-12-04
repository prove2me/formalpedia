-- Prove2me | Theorems.hex_9a.hex_6a.Thm_Formalism_FourierDecayAlt_P_CutBP_jgq_continuousOn
-- name    : Formalism.FourierDecayAlt.P.CutBP.jgq_continuousOn
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:14:45.276087+00:00
-- url     : https://prove2.me/theorems/9a6a224f-a40f-50f6-813c-eb603cba03e7
-- title:
--   Cut BP: jgq continuous On
-- statement:
--   The Cut BP construction uses the jgq continuous On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutDomCutInt.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutDomCutInt.lean#L23-L26

import Definitions.hex_67.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_PtwCut
import Definitions.hex_79.hex_e3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_L2BoundAtBuiltPlaceHolds
import Definitions.hex_3d.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEnTrSmooth
import Definitions.hex_9a.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InvariantOperatorUnderJacquet
import Definitions.hex_6b.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellOpenDomain
import Definitions.hex_86.hex_89.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellHermitian
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_d0.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaCutoffLimit
import Definitions.hex_4b.hex_33.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutDomCutInt
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem Formalism.FourierDecayAlt.P.CutBP.jgq_continuousOn (D : B.RealPlaceData k r Wp Wq) {A : ℝ} {H : B.Mat k r → (Wq →L[ℂ] Wp)}
    (hT : JF.TransportedAlt k r A 0) (hH : B.InCC A 0 H) :
    ContinuousOn (fun q => B.JF D H (B.gq D q)) (JF.QDom k r D.z D.z') := by sorry
