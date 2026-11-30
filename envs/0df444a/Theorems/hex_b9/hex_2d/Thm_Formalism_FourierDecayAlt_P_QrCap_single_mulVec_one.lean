-- Prove2me | Theorems.hex_b9.hex_2d.Thm_Formalism_FourierDecayAlt_P_QrCap_single_mulVec_one
-- name    : Formalism.FourierDecayAlt.P.QrCap.single_mulVec_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:50:52.253835+00:00
-- url     : https://prove2.me/theorems/b92dde58-f188-507e-98cf-bf068e7ae392
-- title:
--   Qr Cap: single mul Vec one
-- statement:
--   The Qr Cap construction uses the single mul Vec one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SingleMulVecOne.lean#L67-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SingleMulVecOne.lean#L67-L73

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
variable {z : Fin (2 * r + k + 1) → ℂ} {g : Mx k r}

theorem Formalism.FourierDecayAlt.P.QrCap.single_mulVec_one {n : ℕ} (x y : Fin n) (v : Fin n → ℂ) : Matrix.single x y (1 : ℂ) *ᵥ v = v y • bvec x := by sorry
