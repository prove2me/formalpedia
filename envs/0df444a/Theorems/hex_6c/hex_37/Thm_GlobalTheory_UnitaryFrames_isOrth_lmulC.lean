-- Prove2me | Theorems.hex_6c.hex_37.Thm_GlobalTheory_UnitaryFrames_isOrth_lmulC
-- name    : GlobalTheory.UnitaryFrames.isOrth_lmulC
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T07:03:29.548244+00:00
-- url     : https://prove2.me/theorems/6c37a0e1-1146-41c3-a0e2-7f566f60a5fe
-- title:
--   Unitary Frames: is Orth lmul C
-- statement:
--   The Unitary Frames construction uses the is Orth lmul C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/DetNeZeroOfIsOrth.lean#L94-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/DetNeZeroOfIsOrth.lean#L94-L99

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_12.hex_88.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_DetNeZeroOfIsOrth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix ComplexConjugate
open GlobalTheory GlobalTheory.UnitaryFrames
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.UnitaryFrames.isOrth_lmulC {r : ℕ} (X : Data E r) {n : X.Ψ → Matrix (Fin r) (Fin r) ℂ}
    (hn : X.IsUnitaryC n) {x : Frame X.Ψ r} (hx : IsOrth X x) : IsOrth X (X.lmulC n x) := by sorry
