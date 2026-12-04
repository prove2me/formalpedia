-- Prove2me | Theorems.hex_6c.hex_2f.Thm_Formalism_FourierDecayAlt_P_CutBP_xD_zero_of_const
-- name    : Formalism.FourierDecayAlt.P.CutBP.xD_zero_of_const
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T15:48:12.737939+00:00
-- url     : https://prove2.me/theorems/6c2fc440-e64d-5d7b-990f-b989d358b35d
-- title:
--   Cut BP: x D zero of const
-- statement:
--   The Cut BP construction uses the x D zero of const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFCutSup.lean#L41-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFCutSup.lean#L41-L47

import Definitions.hex_21.hex_c2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopDomPtw
import Definitions.hex_b1.hex_41.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFCutSup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Filter Topology
noncomputable section

theorem Formalism.FourierDecayAlt.P.CutBP.xD_zero_of_const {φ : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (c : ℝ) (hφ : ∀ y ∈ U, φ y = c) :
    ∀ y ∈ U, xD φ y = 0 := by sorry
