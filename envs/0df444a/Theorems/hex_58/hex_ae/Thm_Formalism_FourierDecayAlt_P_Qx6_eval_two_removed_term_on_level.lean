-- Prove2me | Theorems.hex_58.hex_ae.Thm_Formalism_FourierDecayAlt_P_Qx6_eval_two_removed_term_on_level
-- name    : Formalism.FourierDecayAlt.P.Qx6.eval_two_removed_term_on_level
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:47:45.79472+00:00
-- url     : https://prove2.me/theorems/58ae95e8-c937-55ea-9bba-81960dd6650f
-- title:
--   Qx6: eval two removed term on level
-- statement:
--   The Qx6 construction uses the eval two removed term on level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/QxChain.lean#L1543-L1559
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/QxChain.lean#L1543-L1559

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
variable (R : Rules) (hz : inWb k r z) (hz' : inWb k r z') (hD : IsDom k r z z' l.castSucc D) {J : Mx k r → E}
  (hJ : SmoothLev k r l.castSucc D J) (hl : LeftEq k r z l.castSucc D J) (hr : RightEq k r z' l.castSucc D J)
include hz hz' hl hr

theorem Formalism.FourierDecayAlt.P.Qx6.eval_two_removed_term_on_level (u : ℂ) :
    IntJ (rho E R.w l hD.1) (VLeft z l.castSucc hD.1) (J0 hD.1 hJ)
      (∑ w : Fin (mdim k r l.succ), ∑ w' : Fin (mdim k r l.succ), ∑ x : Fin (mdim k r l.succ),
        ∑ x' : Fin (mdim k r l.succ),
            if w ≠ w' ∧ x ≠ x' then ((sg2 w w' * sg2 x x' : ℤ) : Module.End ℂ (levData E l.castSucc hD.1).V) *
              (E0 E l.castSucc hD.1 (v0 k l w) (e0 k l) * E0 E l.castSucc hD.1 (es0 k l) (v0 k l x) *
                qminor (E0 E l.castSucc hD.1) (v0 k l ∘ skip2 (min w w') (max w w'))
                  (v0 k l ∘ skip2 (min x x') (max x x')) (u - 2) *
                E0 E l.castSucc hD.1 (e0 k l) (v0 k l x') * E0 E l.castSucc hD.1 (v0 k l w') (es0 k l))
            else 0) (doubleRemovedMinorTerm E l hD.1 z z' u) := by sorry
