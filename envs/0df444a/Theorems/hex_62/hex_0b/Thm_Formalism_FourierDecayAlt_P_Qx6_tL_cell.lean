-- Prove2me | Theorems.hex_62.hex_0b.Thm_Formalism_FourierDecayAlt_P_Qx6_tL_cell
-- name    : Formalism.FourierDecayAlt.P.Qx6.tL_cell
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T05:35:07.310755+00:00
-- url     : https://prove2.me/theorems/620bcee9-3ffc-4432-948c-0a034f4c6ae1
-- title:
--   Qx6: t L cell
-- statement:
--   The Qx6 construction uses the t L cell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/QxChain.lean#L1808-L1872
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/QxChain.lean#L1808-L1872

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

theorem Formalism.FourierDecayAlt.P.Qx6.tL_cell {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {k r : ℕ} (z z' : Fin (2 * r + k + 1) → ℂ)
    (l : Fin r) (Y : ℂ) (f : Mx k r → E) {c : ℂ} (hc : c ≠ 0) {g₁ : Mx k r} (hg₁ : g₁ ∈ Glev k r l.succ) :
    tL k r z z' l.castSucc Y 0 1 f (w1 k r l c * g₁) =
        -(c • qminorOp (EH k r) (posL k r l.castSucc ∘ skip1 (e0 k l)) (posL k r l.castSucc ∘ skip1 (e0 k l))
          (uC k r l.castSucc Y - 1) f (w1 k r l c * g₁)) ∧
      tL k r z z' l.castSucc Y 1 0 f (w1 k r l c * g₁) =
        -(star c • qminorOp (EH k r) (posL k r l.castSucc ∘ skip1 (es0 k l)) (posL k r l.castSucc ∘ skip1 (es0 k l))
          (uC k r l.castSucc Y) f (w1 k r l c * g₁)) ∧
      tL k r z z' l.castSucc Y 1 1 f (w1 k r l c * g₁) =
        (c * star c) • qminorOp (EH k r) (posL k r l.castSucc ∘ skip2 (e0 k l) (es0 k l))
          (posL k r l.castSucc ∘ skip2 (e0 k l) (es0 k l)) (uC k r l.castSucc Y - 1) f (w1 k r l c * g₁) := by sorry
