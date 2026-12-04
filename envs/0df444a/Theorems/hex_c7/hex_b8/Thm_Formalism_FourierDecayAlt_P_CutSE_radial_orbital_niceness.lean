-- Prove2me | Theorems.hex_c7.hex_b8.Thm_Formalism_FourierDecayAlt_P_CutSE_radial_orbital_niceness
-- name    : Formalism.FourierDecayAlt.P.CutSE.radial_orbital_niceness
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T14:19:11.561509+00:00
-- url     : https://prove2.me/theorems/c7b8db50-4a23-5b9f-82fd-806d111c491c
-- title:
--   Cut SE: radial orbital niceness
-- statement:
--   The Cut SE construction uses the radial orbital niceness property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDJNice.lean#L9-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDJNice.lean#L9-L16

import Definitions.hex_51.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDOpFF
import Definitions.hex_2a.hex_04.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDJNice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.CutSE.radial_orbital_niceness : RDJNice := by sorry
