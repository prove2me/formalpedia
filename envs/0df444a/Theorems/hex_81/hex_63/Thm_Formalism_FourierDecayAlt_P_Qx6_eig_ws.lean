-- Prove2me | Theorems.hex_81.hex_63.Thm_Formalism_FourierDecayAlt_P_Qx6_eig_ws
-- name    : Formalism.FourierDecayAlt.P.Qx6.eig_ws
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T05:21:15.929739+00:00
-- url     : https://prove2.me/theorems/81638d1d-5b46-4413-978f-58770452f398
-- title:
--   Qx6: eig ws
-- statement:
--   The Qx6 construction uses the eig ws property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/QxChain.lean#L1411-L1416
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/QxChain.lean#L1411-L1416

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset Filter Topology
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {z z' : Fin (2 * r + k + 1) → ℂ} {l : Fin r}
  {D : Set (Mx k r)}

theorem Formalism.FourierDecayAlt.P.Qx6.eig_ws (hRR : RuleRight) (hz' : inWb k r z') (hD : IsOpen D) {J : Mx k r → E}
    (hJ : SmoothLev k r l.castSucc D J) (hr : RightEq k r z' l.castSucc D J) (w : Fin (mdim k r l.succ)) :
    E0 E l.castSucc hD (v0 k l w) (es0 k l) (J0 hD hJ) = xbv k r z' l.succ w • J0 hD hJ := by sorry
