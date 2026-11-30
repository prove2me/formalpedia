-- Prove2me | Theorems.hex_a8.hex_b7.Thm_Formalism_FourierDecayAlt_P_Qx6_stp_q_ees
-- name    : Formalism.FourierDecayAlt.P.Qx6.stp_q_ees
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:00:51.316285+00:00
-- url     : https://prove2.me/theorems/a8b7b61d-f7c7-5634-b239-4a216c1ba49a
-- title:
--   Qx6: stp q ees
-- statement:
--   The Qx6 construction uses the stp q ees property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/QxChain.lean#L2330-L2333
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/QxChain.lean#L2330-L2333

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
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

theorem Formalism.FourierDecayAlt.P.Qx6.stp_q_ees (hD : IsOpen D) (u : ℂ) :
    qminor (E0 E l.castSucc hD) (skip2 (e0 k l) (es0 k l)) (skip2 (e0 k l) (es0 k l)) u =
      qminor (E0 E l.castSucc hD) (v0 k l) (v0 k l) u := by sorry
