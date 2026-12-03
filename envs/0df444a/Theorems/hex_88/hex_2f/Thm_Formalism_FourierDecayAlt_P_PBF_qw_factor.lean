-- Prove2me | Theorems.hex_88.hex_2f.Thm_Formalism_FourierDecayAlt_P_PBF_qw_factor
-- name    : Formalism.FourierDecayAlt.P.PBF.qw_factor
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T06:49:34.460333+00:00
-- url     : https://prove2.me/theorems/882f2c31-d921-570d-82eb-600767b26ca1
-- title:
--   PBF: qw factor
-- statement:
--   The PBF construction uses the qw factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InsertUnitMatrixZeroApply.lean#L60-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InsertUnitMatrixZeroApply.lean#L60-L93

import Definitions.hex_5c.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PrStarFst
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Definitions.hex_f4.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InsertUnitMatrixZeroApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBF
open Finset Formalism.FourierDecayAlt.Wd
variable (P : M.Par)

theorem Formalism.FourierDecayAlt.P.PBF.qw_factor {S : Type} (q : ℂ → ℂ) (u : List (Letter ℂ S)) (y : ℝ)
    (h : ∀ l ∈ u, ∃ Y : ℝ, l.pt = Y ∧ 2 < |y - Y|) : ∃ c : ℝ, 0 < c ∧ qw q u (y : ℂ) = (c : ℂ) * q y := by sorry
