-- Prove2me | Theorems.hex_6f.hex_d9.Thm_Formalism_FourierDecayAlt_P_CutSHD_norm_le_rho
-- name    : Formalism.FourierDecayAlt.P.CutSHD.norm_le_rho
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T02:27:14.83286+00:00
-- url     : https://prove2.me/theorems/6fd9405c-e49f-572e-8250-5a34f64467c7
-- title:
--   Cut SHD: norm le rho
-- statement:
--   The Cut SHD construction uses the norm le rho property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSHFamJFDeriv.lean#L70-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSHFamJFDeriv.lean#L70-L84

import Definitions.hex_66.hex_87.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSH2
import Definitions.hex_d2.hex_2c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHFamJFOK
import Definitions.hex_2c.hex_f6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHFamDeriv
import Definitions.hex_4f.hex_6b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHCellTie
import Definitions.hex_af.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LUFactorOrbitBounds
import Definitions.hex_f4.hex_12.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ThetaConjOfParts
import Definitions.hex_09.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JfBetaAdjCOfLemmaBNorm
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_98.hex_11.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GNConjTranspose
import Definitions.hex_ff.hex_95.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHFamJFDeriv
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSHD
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P.PBH Formalism.FourierDecayAlt.P.CutSH
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]

theorem Formalism.FourierDecayAlt.P.CutSHD.norm_le_rho (D : B.RealPlaceData k r Wp Wq) {p : B.SS k r} (hp : D.inSS p) (A : Wq →L[ℂ] Wp) :
    ‖A‖ ≤ ‖(D.π (Matrix.of p.1.1)).comp (A.comp (D.π' (Matrix.of p.2.1)⁻¹))‖ := by sorry
