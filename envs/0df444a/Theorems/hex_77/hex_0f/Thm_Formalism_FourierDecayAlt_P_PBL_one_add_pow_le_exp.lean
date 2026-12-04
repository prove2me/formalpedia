-- Prove2me | Theorems.hex_77.hex_0f.Thm_Formalism_FourierDecayAlt_P_PBL_one_add_pow_le_exp
-- name    : Formalism.FourierDecayAlt.P.PBL.one_add_pow_le_exp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:53:27.847519+00:00
-- url     : https://prove2.me/theorems/770faccb-0582-50b1-8e42-eeecdc636668
-- title:
--   PBL: one add pow le exp
-- statement:
--   The PBL construction uses the one add pow le exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OneAddPowLeExp.lean#L87-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OneAddPowLeExp.lean#L87-L89

import Definitions.hex_7d.hex_78.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopRatio
import Definitions.hex_e0.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutIntervalLong
import Definitions.hex_f4.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Interlace
import Definitions.hex_3a.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaFactorisation
import Definitions.hex_46.hex_ab.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OneAddPowLeExp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBL
open Formalism.FourierDecayAlt NumberField Finset
noncomputable section
open Classical

theorem Formalism.FourierDecayAlt.P.PBL.one_add_pow_le_exp (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : (1 + x) ^ n ≤ Real.exp (n * x) := by sorry
