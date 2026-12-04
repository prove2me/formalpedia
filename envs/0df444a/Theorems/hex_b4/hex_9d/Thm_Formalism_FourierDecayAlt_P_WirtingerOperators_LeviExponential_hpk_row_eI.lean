-- Prove2me | Theorems.hex_b4.hex_9d.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_LeviExponential_hpk_row_eI
-- name    : Formalism.FourierDecayAlt.P.WirtingerOperators.LeviExponential.hpk_row_eI
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:08:10.217701+00:00
-- url     : https://prove2.me/theorems/b49d989b-fca8-5a9a-828f-91e3cc638d79
-- title:
--   Levi Exponential: hpk row e I
-- statement:
--   The Levi Exponential construction uses the hpk row e I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SandwichApply.lean#L27-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SandwichApply.lean#L27-L32

import Definitions.hex_46.hex_e3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParamCommF
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_8b.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SandwichApply
import Theorems.hex_21.hex_66.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_hpk_row_eI
import Theorems.hex_cc.hex_e9.Thm_P2M_PI_MirrorSection__hpk_row_eI_d7a4b6370995

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.WirtingerOperators Formalism.FourierDecayAlt.P.WirtingerOperators.LeviExponential
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.LevelPointCoordinates

theorem Formalism.FourierDecayAlt.P.WirtingerOperators.LeviExponential.hpk_row_eI (k r : ℕ) (a : Fin r) (q : Fin (2 * r + k + 1)) :
    Hpk k r (eI k r a) q = if a.val + q.val = 2 * r + k then 1 else 0 := by sorry
