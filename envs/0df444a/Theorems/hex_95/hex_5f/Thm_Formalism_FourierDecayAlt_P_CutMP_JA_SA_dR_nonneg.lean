-- Prove2me | Theorems.hex_95.hex_5f.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SA_dR_nonneg
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.SA.dR_nonneg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:54:11.633946+00:00
-- url     : https://prove2.me/theorems/955f91eb-17b5-5073-88b1-2f48c22f04b7
-- title:
--   SA: d R nonneg
-- statement:
--   The SA construction uses the d R nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAStarOpFundQ.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAStarOpFundQ.lean#L20-L22

import Definitions.hex_b5.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAStarOp2
import Definitions.hex_f0.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAStarOpFundQ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA MeasureTheory
open scoped ComplexConjugate
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SA
open Formalism.FourierDecayAlt.P.MAx2.Adj
noncomputable section
variable {r : ℕ} {TT : ℝ}

theorem Formalism.FourierDecayAlt.P.CutMP.JA.SA.dR_nonneg (x : E r) : 0 ≤ dR x := by sorry
