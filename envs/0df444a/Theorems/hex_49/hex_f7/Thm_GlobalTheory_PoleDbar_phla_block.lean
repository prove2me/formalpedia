-- Prove2me | Theorems.hex_49.hex_f7.Thm_GlobalTheory_PoleDbar_phla_block
-- name    : GlobalTheory.PoleDbar.phla_block
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T18:11:31.036157+00:00
-- url     : https://prove2.me/theorems/49f7f1d7-11c1-5ccd-8ca8-9a9c187195ba
-- title:
--   Pole Dbar: phla block
-- statement:
--   The Pole Dbar construction uses the phla block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/ExistsPhlaBound.lean#L59-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/ExistsPhlaBound.lean#L59-L80

import Mathlib
import Definitions.hex_5d.hex_05.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_FreeBallIffOfDimXEqZero
import Definitions.hex_23.hex_06.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MuFSublevelLtTop
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_4b.hex_dc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfC
import Definitions.hex_94.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfC
import Definitions.hex_f6.hex_34.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExhaustFStatementPf
import Definitions.hex_a8.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsPhlaBound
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
open GlobalTheory GlobalTheory.PoleDbar
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.PoleDbar.phla_block {r : ℕ} (X : Data E r) {x0 : Frame X.Ψ r} (h0 : IsOrth X x0) (a a' : X.Ψ → ℤ)
    {z : V (nd X)} (hz : z ∈ OmF X x0) :
    phla X (fun τ (i : Fin r) => if (i : ℕ) < X.p0 then a τ else a' τ) (cpt X x0 z) =
      ∑ τ, ((a τ : ℝ) - a' τ) * IW.Lm X (cpt X x0 z) τ ⟨X.p0, Nat.lt_succ_of_le X.p0_le⟩ := by sorry
