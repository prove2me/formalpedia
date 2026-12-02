-- Prove2me | Theorems.hex_95.hex_6f.Thm_GlobalTheory_SublevelFin_minor_sq_le
-- name    : GlobalTheory.SublevelFin.minor_sq_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T18:11:20.530655+00:00
-- url     : https://prove2.me/theorems/956fa0ae-cf26-56ab-b8b8-f8cbf13a1d47
-- title:
--   Sublevel Fin: minor sq le
-- statement:
--   The Sublevel Fin construction uses the minor sq le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/MuFSublevelLtTop.lean#L42-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/MuFSublevelLtTop.lean#L42-L55

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_8a.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_OneLeMinorOfIsOrth
import Definitions.hex_91.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_IsUpqSubmatrix
import Definitions.hex_4b.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MuFLtTopOfIsCompact
import Definitions.hex_23.hex_06.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MuFSublevelLtTop
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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

theorem GlobalTheory.SublevelFin.minor_sq_le {r : ℕ} (X : Data E r) {x0 x b : Frame X.Ψ r} (h0 : IsOrth X x0)
    (hx : IsOrth X x) (hb : b ∈ Bor X.Ψ r) {z : V (nd X)} (hz : z ∈ OmF X x0)
    (he : cpt X x0 z = rmul x b) {a : ℝ} (ha : rhF X x0 z ≤ a) (τ : X.Ψ) :
    ‖lminor ((mat x0 τ)⁻¹ * mat x τ) ⟨X.p0, Nat.lt_succ_of_le X.p0_le⟩‖ ^ 2 ≤ Real.exp a := by sorry
