-- Prove2me | Theorems.hex_6b.hex_1b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_ka_comp
-- name    : ReciprocityTheory.ChartRestriction.G.AR.Up.PoinPf.ka_comp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T07:56:28.822331+00:00
-- url     : https://prove2.me/theorems/6b1b643d-da41-5a92-89d4-b5e3fcfd5dc9
-- title:
--   Poin Pf: ka comp
-- statement:
--   The Poin Pf construction uses the ka comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/UpperBounds/PoinStatementPfH.lean#L147-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/UpperBounds/PoinStatementPfH.lean#L147-L206

import Definitions.hex_bc.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PoinStatementPfG
import Definitions.hex_13.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PoinStatementPfH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.PoinPf
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Filter
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem ReciprocityTheory.ChartRestriction.G.AR.Up.PoinPf.ka_comp (X : Data E r) {x0 : Frame X.Ψ r} (hx0 : IsOrth X x0) {bb : ℝ} (hbb : 0 ≤ bb) :
    ∃ ρ1 > 0, ∀ x, IsOrth X x → ∀ w : V (nd X), ‖w‖ < ρ1 →
      kaY X x0 bb (cpt X x w) ≤ Real.exp (bb * (3 * X.Ψ.card * Real.log 2)) * kaY X x0 bb x := by sorry
