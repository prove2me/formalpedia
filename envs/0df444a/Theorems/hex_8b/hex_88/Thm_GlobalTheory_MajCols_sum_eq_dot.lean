-- Prove2me | Theorems.hex_8b.hex_88.Thm_GlobalTheory_MajCols_sum_eq_dot
-- name    : GlobalTheory.MajCols.sum_eq_dot
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T03:50:46.000479+00:00
-- url     : https://prove2.me/theorems/8b88ce5e-8476-5301-a72f-58af676d356a
-- title:
--   Maj Cols: sum eq dot
-- statement:
--   The Maj Cols construction uses the sum eq dot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MajorantEqOfFirstColumnsChange.lean#L42-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MajorantEqOfFirstColumnsChange.lean#L42-L44

import Mathlib
import Definitions.hex_30.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartBottomLeftBlock
import Definitions.hex_c2.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajorantEqOfFirstColumnsChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.ChartGraph
open scoped ComplexConjugate
open scoped Matrix
open GlobalTheory GlobalTheory.MajCols

theorem GlobalTheory.MajCols.sum_eq_dot {p : ℕ} (M : Matrix (Fin p) (Fin p) ℂ) (w w' : Fin p → ℂ) :
    ∑ a, ∑ b, w a * M a b * w' b = w ⬝ᵥ (M *ᵥ w') := by sorry
