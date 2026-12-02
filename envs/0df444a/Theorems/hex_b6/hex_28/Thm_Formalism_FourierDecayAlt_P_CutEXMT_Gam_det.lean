-- Prove2me | Theorems.hex_b6.hex_28.Thm_Formalism_FourierDecayAlt_P_CutEXMT_Gam_det
-- name    : Formalism.FourierDecayAlt.P.CutEXMT.Gam_det
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:40:42.005876+00:00
-- url     : https://prove2.me/theorems/b628c500-d907-5f2b-80a1-f513bbe3ee5d
-- title:
--   Cut EXMT: Gam det
-- statement:
--   The Cut EXMT construction uses the Gam det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutEXMTC.lean#L34-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutEXMTC.lean#L34-L37

import Definitions.hex_7e.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXMTB
import Definitions.hex_9b.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXMTC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutEXMT
open Formalism.FourierDecayAlt
variable {n : ℕ}
variable {r : ℕ} {X : Type}

theorem Formalism.FourierDecayAlt.P.CutEXMT.Gam_det (p : ((Fin r → Fin r → ℂ) × X) × (G.UT r → ℂ)) :
    (Matrix.of (Gam p).1).det = (Matrix.of p.1.1).det := by sorry
