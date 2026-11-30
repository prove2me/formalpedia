-- Prove2me | Theorems.hex_99.hex_cf.Thm_GroundTheory_Global_mellin_exp_neg_pi_mul_sq
-- name    : GroundTheory.Global.mellin_exp_neg_pi_mul_sq
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T07:57:31.816938+00:00
-- url     : https://prove2.me/theorems/99cfa1a2-a70f-48cc-99cb-060de174ab80
-- title:
--   Global: mellin exp neg pi mul sq
-- statement:
--   The Global construction uses the mellin exp neg pi mul sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/Gaussian.lean#L81-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/Gaussian.lean#L81-L84

import Mathlib
import Definitions.hex_86.hex_26.Def_GroundTheory_GlobalFields_TateThesis_Gaussian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open Complex MeasureTheory Set Real
open scoped FourierTransform
noncomputable section

theorem GroundTheory.Global.mellin_exp_neg_pi_mul_sq {s : ℂ} (hs : 0 < s.re) :
    mellin (fun t : ℝ ↦ ((Real.exp (-(π * t ^ 2)) : ℝ) : ℂ)) s = Gammaℝ s / 2 := by sorry
