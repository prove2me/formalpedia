-- Prove2me | Theorems.hex_cb.hex_54.Thm_Formalism_FourierDecayAlt_P_Qx6_stp_keys
-- name    : Formalism.FourierDecayAlt.P.Qx6.stp_keys
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:13:47.062136+00:00
-- url     : https://prove2.me/theorems/cb54717f-9bf1-5ff7-bc93-92425fc4c5f5
-- title:
--   Qx6: stp keys
-- statement:
--   The Qx6 construction uses the stp keys property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/QxChain.lean#L2413-L2452
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/QxChain.lean#L2413-L2452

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
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {l : Fin r} {D : Set (Mx k r)}
  (hD : IsOpen D) (z z' : Fin (2 * r + k + 1) → ℂ) (Y : ℂ)
local notation "tt" => tB E l.succ (ho1 l hD) z z' Y
local notation "mm" => mulB E l.succ (ho1 l hD)
local notation "uu" => uC k r l.castSucc Y

theorem Formalism.FourierDecayAlt.P.Qx6.stp_keys :
    mm (aG k l) * capelliDetSecondFactorOrder E l hD z z' uu =
      (bTss E l hD Y * (tt 0 0 * bTee E l hD Y + tt 0 1 * mm (aCi k l)) +
        mm (aCbi k l) * (tt 1 0 * bTee E l hD Y + tt 1 1 * mm (aCi k l))) * mm (aG k l) ∧
    mm (aG k l) * -(mm (aC k l) * borderedMinorLastColumn E l hD z z' (uu - 1)) =
      (bTss E l hD Y * (tt 0 0 * -mm (aC k l) + tt 0 1 * 0) +
        mm (aCbi k l) * (tt 1 0 * -mm (aC k l) + tt 1 1 * 0)) * mm (aG k l) ∧
    mm (aG k l) * -(mm (aCb k l) * bE1 E l hD z z' uu) =
      (-mm (aCb k l) * (tt 0 0 * bTee E l hD Y + tt 0 1 * mm (aCi k l)) +
        0 * (tt 1 0 * bTee E l hD Y + tt 1 1 * mm (aCi k l))) * mm (aG k l) ∧
    mm (aG k l) * (mm (aC k l) * (mm (aCb k l) * mB E l.succ (ho1 l hD) id id (uu - 1))) =
      (-mm (aCb k l) * (tt 0 0 * -mm (aC k l) + tt 0 1 * 0) +
        0 * (tt 1 0 * -mm (aC k l) + tt 1 1 * 0)) * mm (aG k l) := by sorry
