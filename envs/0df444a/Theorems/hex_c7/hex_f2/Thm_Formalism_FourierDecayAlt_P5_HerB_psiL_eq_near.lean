-- Prove2me | Theorems.hex_c7.hex_f2.Thm_Formalism_FourierDecayAlt_P5_HerB_psiL_eq_near
-- name    : Formalism.FourierDecayAlt.P5.HerB.psiL_eq_near
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:54:56.89778+00:00
-- url     : https://prove2.me/theorems/c7f2c674-4a0a-5723-97c5-9683341df48b
-- title:
--   Her B: psi L eq near
-- statement:
--   The Her B construction uses the psi L eq near property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ZeroNotMemTsupportPsiL.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ZeroNotMemTsupportPsiL.lean#L23-L26

import Definitions.hex_58.hex_dc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntMulOfCpt
import Definitions.hex_37.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZeroNotMemTsupportPsiL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerB

theorem Formalism.FourierDecayAlt.P5.HerB.psiL_eq_near (n : ℕ) (c : ℂ) (hc : c ≠ 0) :
    psiL n =ᶠ[𝓝 c] fun w => bumpR (Real.log ‖w‖ / ((n : ℝ) + 1)) := by sorry
