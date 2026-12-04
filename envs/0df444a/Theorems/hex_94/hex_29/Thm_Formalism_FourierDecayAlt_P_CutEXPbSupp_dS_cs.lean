-- Prove2me | Theorems.hex_94.hex_29.Thm_Formalism_FourierDecayAlt_P_CutEXPbSupp_dS_cs
-- name    : Formalism.FourierDecayAlt.P.CutEXPbSupp.dS_cs
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:55:42.343389+00:00
-- url     : https://prove2.me/theorems/94291b59-5691-57aa-98fe-55f30b91a434
-- title:
--   Cut EXPb Supp: d S cs
-- statement:
--   The Cut EXPb Supp construction uses the d S cs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutEXPbSuppHyp.lean#L53-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutEXPbSuppHyp.lean#L53-L53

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

theorem Formalism.FourierDecayAlt.P.CutEXPbSupp.dS_cs (i : Fin m) : dS m i.castSucc = 1 := by sorry
