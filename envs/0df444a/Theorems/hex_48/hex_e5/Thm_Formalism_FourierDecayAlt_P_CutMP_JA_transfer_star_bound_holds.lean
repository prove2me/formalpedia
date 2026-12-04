-- Prove2me | Theorems.hex_48.hex_e5.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_transfer_star_bound_holds
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.transfer_star_bound_holds
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:11:50.689068+00:00
-- url     : https://prove2.me/theorems/48e53113-55bb-532e-ab3b-c1724d62cb71
-- title:
--   JA: transfer star bound holds
-- statement:
--   The JA construction uses the transfer star bound holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJABStar.lean#L433-L442
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJABStar.lean#L433-L442

import Definitions.hex_63.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJA
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_a4.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABStar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA BStar

theorem Formalism.FourierDecayAlt.P.CutMP.JA.transfer_star_bound_holds : JABddStar := by sorry
