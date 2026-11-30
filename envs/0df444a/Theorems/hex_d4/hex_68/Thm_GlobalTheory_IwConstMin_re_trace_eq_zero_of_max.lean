-- Prove2me | Theorems.hex_d4.hex_68.Thm_GlobalTheory_IwConstMin_re_trace_eq_zero_of_max
-- name    : GlobalTheory.IwConstMin.re_trace_eq_zero_of_max
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:16:33.571955+00:00
-- url     : https://prove2.me/theorems/d46847a4-0810-54a6-9ed5-0a98abc3cf10
-- title:
--   Iw Const Min: re trace eq zero of max
-- statement:
--   The Iw Const Min construction uses the re trace eq zero of max property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsNearestPointCosetOrthogonalLieAlgebra.lean#L30-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsNearestPointCosetOrthogonalLieAlgebra.lean#L30-L49

import Mathlib
import Definitions.hex_f5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHsBall
import Definitions.hex_48.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LieAlgebraOfIsCutOutByRealMatrixAlgebra
import Definitions.hex_37.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsNearestPointCosetOrthogonalLieAlgebra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.IwConst
noncomputable section
open GlobalTheory GlobalTheory.IwConstMin
variable {n : ℕ}

theorem GlobalTheory.IwConstMin.re_trace_eq_zero_of_max (X u : Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ t : ℝ, ((NormedSpace.exp ((t : ℂ) • X) * u).trace).re ≤ (u.trace).re) : ((X * u).trace).re = 0 := by sorry
