-- Prove2me | Theorems.hex_49.hex_0f.Thm_Formalism_FourierDecayAlt_P_QrCap_blockW_fix
-- name    : Formalism.FourierDecayAlt.P.QrCap.blockW_fix
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:57:50.545227+00:00
-- url     : https://prove2.me/theorems/490fda8f-13d9-58bd-8664-22c6c6cd6ade
-- title:
--   Qr Cap: block W fix
-- statement:
--   The Qr Cap construction uses the block W fix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SingleMulVecOne.lean#L231-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SingleMulVecOne.lean#L231-L240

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

theorem Formalism.FourierDecayAlt.P.QrCap.blockW_fix (h : Matrix (Fin k) (Fin k) ℂ) {l : Fin (2 * r + k + 1)} (hl : ¬ PI.HwUniqW.InB k r l) :
    PI.UpqRep.blockW k r h *ᵥ bvec l = bvec l := by sorry
