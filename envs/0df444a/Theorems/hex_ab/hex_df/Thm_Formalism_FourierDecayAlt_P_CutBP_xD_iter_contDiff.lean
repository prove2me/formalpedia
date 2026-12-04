-- Prove2me | Theorems.hex_ab.hex_df.Thm_Formalism_FourierDecayAlt_P_CutBP_xD_iter_contDiff
-- name    : Formalism.FourierDecayAlt.P.CutBP.xD_iter_contDiff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T15:47:50.197108+00:00
-- url     : https://prove2.me/theorems/abdf7f4c-d67a-547a-8cd1-22ec49e283fe
-- title:
--   Cut BP: x D iter cont Diff
-- statement:
--   The Cut BP construction uses the x D iter cont Diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFCutSup.lean#L33-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFCutSup.lean#L33-L39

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

theorem Formalism.FourierDecayAlt.P.CutBP.xD_iter_contDiff {φ : ℝ → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (q : ℕ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (xD^[q] φ) := by sorry
