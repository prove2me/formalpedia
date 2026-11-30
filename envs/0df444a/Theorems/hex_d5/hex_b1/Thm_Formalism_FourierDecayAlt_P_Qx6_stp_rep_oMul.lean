-- Prove2me | Theorems.hex_d5.hex_b1.Thm_Formalism_FourierDecayAlt_P_Qx6_stp_rep_oMul
-- name    : Formalism.FourierDecayAlt.P.Qx6.stp_rep_oMul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:00:51.078723+00:00
-- url     : https://prove2.me/theorems/d5b1ddca-8a8e-5db7-9d18-53d1a1b024c1
-- title:
--   Qx6: stp rep o Mul
-- statement:
--   The Qx6 construction uses the stp rep o Mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/QxChain.lean#L2368-L2373
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/QxChain.lean#L2368-L2373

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

theorem Formalism.FourierDecayAlt.P.Qx6.stp_rep_oMul {X : Type*} [AddCommGroup X] [Module ℂ X] {H : HatData X} {M N : OM X}
    {M' N' : Fin 2 → Fin 2 → Module.End ℂ H.V} (hM : ∀ a b, HatData.Rep H (M a b) (M' a b))
    (hN : ∀ a b, HatData.Rep H (N a b) (N' a b)) (a b : Fin 2) :
    HatData.Rep H (oMul M N a b) (M' a 0 * N' 0 b + M' a 1 * N' 1 b) := by sorry
