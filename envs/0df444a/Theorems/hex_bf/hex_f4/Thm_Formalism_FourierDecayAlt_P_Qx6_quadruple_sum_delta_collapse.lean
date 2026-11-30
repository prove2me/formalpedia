-- Prove2me | Theorems.hex_bf.hex_f4.Thm_Formalism_FourierDecayAlt_P_Qx6_quadruple_sum_delta_collapse
-- name    : Formalism.FourierDecayAlt.P.Qx6.quadruple_sum_delta_collapse
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T17:07:47.046201+00:00
-- url     : https://prove2.me/theorems/bff4ffd7-54f3-40e8-aa5d-65340c43e747
-- title:
--   Qx6: quadruple sum delta collapse
-- statement:
--   The Qx6 construction uses the quadruple sum delta collapse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/QxChain.lean#L1790-L1796
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/QxChain.lean#L1790-L1796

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

theorem Formalism.FourierDecayAlt.P.Qx6.quadruple_sum_delta_collapse {X : Type*} [AddCommMonoid X] {n : ℕ} (F : Fin n → Fin n → Fin n → Fin n → X) (a b c d : Fin n) :
    (∑ i, ∑ i', ∑ j, ∑ j', if i = a ∧ i' = b ∧ j = c ∧ j' = d then F i i' j j' else 0) = F a b c d := by sorry
