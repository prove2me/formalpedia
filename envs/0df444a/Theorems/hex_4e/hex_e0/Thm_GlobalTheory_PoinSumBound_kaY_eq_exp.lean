-- Prove2me | Theorems.hex_4e.hex_e0.Thm_GlobalTheory_PoinSumBound_kaY_eq_exp
-- name    : GlobalTheory.PoinSumBound.kaY_eq_exp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:58:55.113754+00:00
-- url     : https://prove2.me/theorems/4ee01b27-de8e-53b9-a147-ba5701b3454d
-- title:
--   Poin Sum Bound: ka Y eq exp
-- statement:
--   The Poin Sum Bound construction uses the ka Y eq exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PoinConvBdd.lean#L26-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PoinConvBdd.lean#L26-L35

import Mathlib
import Definitions.hex_5d.hex_05.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_FreeBallIffOfDimXEqZero
import Definitions.hex_2a.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PoinStatementPf
import Definitions.hex_b4.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoinConvBdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory
open scoped ENNReal
open GlobalTheory GlobalTheory.PoinSumBound
open Topology Filter ReciprocityTheory.ChartRestriction.G.AR.Up.PoinPf
open scoped Matrix ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.PoinSumBound.kaY_eq_exp (X : Data E r) {x0 y : Frame X.Ψ r} (h0 : IsOrth X x0) (hy : y ∈ X.dom) (s : ℝ) :
    kaY X x0 s y = Real.exp (-(s * GlobalTheory.Up.rhX X x0 y)) := by sorry
