-- Prove2me | Theorems.hex_71.hex_16.Thm_Formalism_FourierDecayAlt_P_QrCap_hpart2_self
-- name    : Formalism.FourierDecayAlt.P.QrCap.hpart2_self
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:38:18.665773+00:00
-- url     : https://prove2.me/theorems/7116b5d1-23cf-5c3e-b03c-c0812f0fccd3
-- title:
--   Qr Cap: hpart2 self
-- statement:
--   The Qr Cap construction uses the hpart2 self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SingleMulVecOne.lean#L111-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SingleMulVecOne.lean#L111-L116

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

theorem Formalism.FourierDecayAlt.P.QrCap.hpart2_self {m : ℕ} (Bs : Fin m → Fin (2 * r + k + 1) → ℂ) (a : Fin m) :
    hpart2 (Hpk k r) (unitB (Hpk k r) Bs a a) = (-Complex.I) • unitB (Hpk k r) Bs a a := by sorry
