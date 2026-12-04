-- Prove2me | Theorems.hex_93.hex_bb.Thm_Formalism_FourierDecayAlt_P_CutBP_nPt_nonneg_loc
-- name    : Formalism.FourierDecayAlt.P.CutBP.nPt_nonneg_loc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T14:36:41.978124+00:00
-- url     : https://prove2.me/theorems/93bbcd2d-a8d2-54f0-9737-d5a53322fc96
-- title:
--   Cut BP: n Pt nonneg loc
-- statement:
--   The Cut BP construction uses the n Pt nonneg loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGermLowFibre.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGermLowFibre.lean#L28-L30

import Definitions.hex_86.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermLow
import Definitions.hex_d0.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegralBoundOfParts
import Definitions.hex_02.hex_fa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermLowFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt MeasureTheory
open scoped ComplexConjugate
noncomputable section
open Classical

theorem Formalism.FourierDecayAlt.P.CutBP.nPt_nonneg_loc (P : M.Par) (TT : ℝ) (a : C.LPt) (j : ℕ) (ha : D.IsLocPt a j) (hj : j ≤ P.r) :
    0 ≤ TBB.nPt P.k P.r TT a := by sorry
