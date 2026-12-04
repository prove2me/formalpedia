-- Prove2me | Theorems.hex_8a.hex_ac.Thm_Formalism_FourierDecayAlt_P_StandardPairingDecay_norm_exp_sub_one_of_re
-- name    : Formalism.FourierDecayAlt.P.StandardPairingDecay.norm_exp_sub_one_of_re
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:19:15.587608+00:00
-- url     : https://prove2.me/theorems/8aac6bc9-eb59-5602-9686-afe192435508
-- title:
--   Standard Pairing Decay: norm exp sub one of re
-- statement:
--   The Standard Pairing Decay construction uses the norm exp sub one of re property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormExpMulISubOne.lean#L25-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormExpMulISubOne.lean#L25-L30

import Definitions.hex_b3.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBFVnice
import Definitions.hex_e6.hex_f8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormExpMulISubOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Complex
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StandardPairingDecay
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.StandardPairingDecay.norm_exp_sub_one_of_re (z : ℂ) (hz : z.re = 0) : ‖Complex.exp z - 1‖ ≤ ‖z‖ := by sorry
