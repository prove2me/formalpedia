-- Prove2me | Theorems.hex_bb.hex_01.Thm_Formalism_FourierDecayAlt_P_Qx6_double_skip_first_last_basis
-- name    : Formalism.FourierDecayAlt.P.Qx6.double_skip_first_last_basis
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:59:59.901836+00:00
-- url     : https://prove2.me/theorems/bb014026-f191-5245-8721-3e2b9d9def2b
-- title:
--   Qx6: double skip first last basis
-- statement:
--   The Qx6 construction uses the double skip first last basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/QxChain.lean#L909-L922
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/QxChain.lean#L909-L922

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
variable (k) {r : ℕ} (l : Fin r)

theorem Formalism.FourierDecayAlt.P.Qx6.double_skip_first_last_basis : skip2 (e0 k l) (es0 k l) = v0 k l ∘ Fin.cast (by rw [mdim_eq]; rfl) := by sorry
