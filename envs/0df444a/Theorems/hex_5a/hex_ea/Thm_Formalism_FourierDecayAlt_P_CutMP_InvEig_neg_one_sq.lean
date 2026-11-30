-- Prove2me | Theorems.hex_5a.hex_ea.Thm_Formalism_FourierDecayAlt_P_CutMP_InvEig_neg_one_sq
-- name    : Formalism.FourierDecayAlt.P.CutMP.InvEig.neg_one_sq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:01:42.142477+00:00
-- url     : https://prove2.me/theorems/5aea8311-d2c7-5ddc-a182-d90fc4a68c55
-- title:
--   Inv Eig: neg one sq
-- statement:
--   The Inv Eig construction uses the neg one sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvEig.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvEig.lean#L11-L12

import Definitions.hex_8b.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvDefs
import Definitions.hex_db.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvEig
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.InvEig
open Matrix
noncomputable section

theorem Formalism.FourierDecayAlt.P.CutMP.InvEig.neg_one_sq (p : ℕ) : ((-1 : ℂ) ^ p) * (-1) ^ p - 1 = 0 := by sorry
