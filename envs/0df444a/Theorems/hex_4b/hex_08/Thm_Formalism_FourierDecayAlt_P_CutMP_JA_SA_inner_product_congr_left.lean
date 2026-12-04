-- Prove2me | Theorems.hex_4b.hex_08.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SA_inner_product_congr_left
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.SA.inner_product_congr_left
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T19:34:07.544167+00:00
-- url     : https://prove2.me/theorems/4b088f53-709c-56ca-b52a-d3e9f9197c65
-- title:
--   SA: inner product congr left
-- statement:
--   The SA construction uses the inner product congr left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAStarOpModelAdj.lean#L307-L310
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAStarOpModelAdj.lean#L307-L310

import Definitions.hex_b5.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAStarOp2
import Definitions.hex_0b.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAIsAdj
import Definitions.hex_a0.hex_2a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAStarOpModelAdj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R
open scoped ComplexConjugate
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SA
noncomputable section
open Formalism.FourierDecayAlt.P.MAx2.Adj
variable {r : ℕ} {TT : ℝ}

theorem Formalism.FourierDecayAlt.P.CutMP.JA.SA.inner_product_congr_left {f f' g : SmQ r TT}
    (h : ∀ q, (f : Qp r TT → ℂ) q * conj ((g : Qp r TT → ℂ) q) = (f' : Qp r TT → ℂ) q * conj ((g : Qp r TT → ℂ) q)) :
    MA.ip0 f g = MA.ip0 f' g := by sorry
