-- Prove2me | Theorems.hex_80.hex_fe.Thm_Formalism_FourierDecayAlt_P_QrCap_sum_single
-- name    : Formalism.FourierDecayAlt.P.QrCap.sum_single
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:50:55.10011+00:00
-- url     : https://prove2.me/theorems/80fe2589-26c9-5d5a-b89d-381bb6a1b004
-- title:
--   Qr Cap: sum single
-- statement:
--   The Qr Cap construction uses the sum single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SingleMulVecOne.lean#L123-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SingleMulVecOne.lean#L123-L162

import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_6a.hex_5e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightUniqueness_UnitaryOfBlockWMem
import Definitions.hex_75.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SingleMulVecOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.P.QrD
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.QrCap
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.QrCap.sum_single (θ : Fin k → ℝ) :
    ∑ c : Fin k, ((θ c : ℂ) * Complex.I) • Matrix.single (wI k r c.castSucc) (wI k r c.castSucc) (1 : ℂ) =
      Matrix.diagonal (dθ k r θ) := by sorry
