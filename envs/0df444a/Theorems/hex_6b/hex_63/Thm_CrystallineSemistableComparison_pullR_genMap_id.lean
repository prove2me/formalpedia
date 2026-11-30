-- Prove2me | Theorems.hex_6b.hex_63.Thm_CrystallineSemistableComparison_pullR_genMap_id
-- name    : CrystallineSemistableComparison.pullR_genMap_id
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:13:22.623142+00:00
-- url     : https://prove2.me/theorems/6b63b9f2-ed22-5cc1-9d91-8bc661630f32
-- title:
--   Crystalline Semistable Comparison: pull R gen Map id
-- statement:
--   The Crystalline Semistable Comparison construction uses the pull R gen Map id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/GammaIndependence/PullRId.lean#L61-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/GammaIndependence/PullRId.lean#L61-L66

import Mathlib
import Definitions.hex_c8.hex_bf.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HarishChandraFormulaStatement
import Definitions.hex_83.hex_e4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_GammaIndependence_PullRId
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open GlobalTheory.LogCris
open CrystallineSemistableComparison

theorem CrystallineSemistableComparison.pullR_genMap_id {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} (M : Model l K) (n : ℕ)
    (h : 𝟙 M.X ≫ M.p = M.p) : pullR n (Model.genMap (𝟙 M.X) h) (Model.genMap_q _ h) = LinearMap.id := by sorry
