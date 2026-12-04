-- Prove2me | Theorems.hex_8d.hex_6b.Thm_Formalism_FourierDecayAlt_P_CutEXPbSupp_dS_last
-- name    : Formalism.FourierDecayAlt.P.CutEXPbSupp.dS_last
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:55:42.515245+00:00
-- url     : https://prove2.me/theorems/8d6b8f06-885a-5fb0-a26b-61eca03d92aa
-- title:
--   Cut EXPb Supp: d S last
-- statement:
--   The Cut EXPb Supp construction uses the d S last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutEXPbSuppHyp.lean#L55-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutEXPbSuppHyp.lean#L55-L55

import Definitions.hex_ed.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEX2
import Definitions.hex_bd.hex_25.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXPbSuppHyp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutEXPbSupp
variable {m : ℕ}

theorem Formalism.FourierDecayAlt.P.CutEXPbSupp.dS_last : dS m (Fin.last m) = -1 := by sorry
