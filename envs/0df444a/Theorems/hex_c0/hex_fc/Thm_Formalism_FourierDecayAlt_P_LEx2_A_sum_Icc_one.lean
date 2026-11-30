-- Prove2me | Theorems.hex_c0.hex_fc.Thm_Formalism_FourierDecayAlt_P_LEx2_A_sum_Icc_one
-- name    : Formalism.FourierDecayAlt.P.LEx2.A.sum_Icc_one
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T20:19:24.379894+00:00
-- url     : https://prove2.me/theorems/c0fcb14d-ed4a-41ea-8b59-1adf4ea4d390
-- title:
--   A: sum Icc one
-- statement:
--   The A construction uses the sum Icc one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ShiftBound.lean#L206-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ShiftBound.lean#L206-L209

import Definitions.hex_cf.hex_73.Def_Formalism_HermitianCurvature_StatementLE
import Definitions.hex_8c.hex_69.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ShiftBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LEx2 Formalism.FourierDecayAlt.P.LEx2.A
open Formalism.FourierDecayAlt.LE
open MeasureTheory Filter Topology Finset
open scoped ComplexConjugate
noncomputable section

theorem Formalism.FourierDecayAlt.P.LEx2.A.sum_Icc_one (f : ℕ → ℝ) (R : ℕ) : ∑ p ∈ Icc 1 R, f p = ∑ i ∈ range R, f (i + 1) := by sorry
