-- Prove2me | Theorems.hex_aa.hex_07.Thm_GlobalTheory_SublevelFin_muF_sublevel_lt_top
-- name    : GlobalTheory.SublevelFin.muF_sublevel_lt_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T18:07:15.163643+00:00
-- url     : https://prove2.me/theorems/aa0738ed-8288-5e52-8e3a-07d1675eab48
-- title:
--   Sublevel Fin: mu F sublevel lt top
-- statement:
--   The Sublevel Fin construction uses the mu F sublevel lt top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/MuFSublevelLtTop.lean#L57-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/MuFSublevelLtTop.lean#L57-L90

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_8a.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_OneLeMinorOfIsOrth
import Definitions.hex_91.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_IsUpqSubmatrix
import Definitions.hex_4b.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MuFLtTopOfIsCompact
import Definitions.hex_23.hex_06.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MuFSublevelLtTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.SublevelFin
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.SublevelFin.muF_sublevel_lt_top : MeasInvStatement (E := E) → ∀ (r : ℕ) (X : Data E r) (x0 : Frame X.Ψ r), IsOrth X x0 → ∀ a : ℝ,
    muF X x0 {z | rhF X x0 z ≤ a} < ⊤ := by sorry
