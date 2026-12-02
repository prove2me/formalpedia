-- Prove2me | Theorems.hex_ac.hex_4f.Thm_Formalism_FourierDecayAlt_P_CutEXMT_cd_inv
-- name    : Formalism.FourierDecayAlt.P.CutEXMT.cd_inv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:52:10.139576+00:00
-- url     : https://prove2.me/theorems/ac4fffba-8736-492d-81d6-fc7413e85997
-- title:
--   Cut EXMT: cd inv
-- statement:
--   The Cut EXMT construction uses the cd inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutEXMTB.lean#L35-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutEXMTB.lean#L35-L42

import Definitions.hex_fd.hex_ad.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXMTA
import Definitions.hex_7e.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXMTB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutEXMT
open Formalism.FourierDecayAlt
variable {m : ℕ}

theorem Formalism.FourierDecayAlt.P.CutEXMT.cd_inv (i j : Fin m) :
    ContDiffOn ℝ ∞ (fun M : Fin m → Fin m → ℂ => (Matrix.of M)⁻¹ i j) {M | (Matrix.of M).det ≠ 0} := by sorry
