-- Prove2me | Theorems.hex_ab.hex_3a.Thm_Formalism_FourierDecayAlt_P_MAx1_An_var_eq_iff
-- name    : Formalism.FourierDecayAlt.P.MAx1.An.var_eq_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T08:54:40.494582+00:00
-- url     : https://prove2.me/theorems/ab3ac3df-7380-5ee5-a3d0-bab7c742f594
-- title:
--   An: var eq iff
-- statement:
--   The An construction uses the var eq iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CoordinateCommuteRaisingConstant.lean#L5895-L5901
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CoordinateCommuteRaisingConstant.lean#L5895-L5901

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx1 Formalism.FourierDecayAlt.P.MAx1.An
open Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt
open scoped ComplexConjugate
noncomputable section
variable {r : ℕ} {TT : ℝ}

theorem Formalism.FourierDecayAlt.P.MAx1.An.var_eq_iff (v w : M.Var r) :
    v = w ↔ ((ofLex v).1 : ℕ) = (ofLex w).1 ∧ (ofLex v).2 = (ofLex w).2 := by sorry
