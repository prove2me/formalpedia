-- Prove2me | Theorems.hex_a7.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PairUnfoldPf_cMeasInv
-- name    : ReciprocityTheory.ChartRestriction.G.AR.Up.PairUnfoldPf.cMeasInv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T10:02:18.674238+00:00
-- url     : https://prove2.me/theorems/a72366e4-565d-5f28-8982-9d382e355db5
-- title:
--   Pair Unfold Pf: c Meas Inv
-- statement:
--   The Pair Unfold Pf construction uses the c Meas Inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/UpperBounds/PairUnfoldPfB.lean#L600-L633
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/UpperBounds/PairUnfoldPfB.lean#L600-L633

import Definitions.hex_52.hex_b6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PairUnfoldPfA
import Definitions.hex_24.hex_89.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PairUnfoldPfB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.PairUnfoldPf
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ENNReal Matrix
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X : Data E r}
  {x0 : Frame X.Ψ r} (D : ExtFPf.LUData X x0) (FF : Set (V (nd X)))

theorem ReciprocityTheory.ChartRestriction.G.AR.Up.PairUnfoldPf.cMeasInv (hM : MeasInvStatement (E := E)) (hx0 : IsOrth X x0) {x0' : Frame X.Ψ r}
    (hx0' : IsOrth X x0') (ψ : Frame X.Ψ r → ℂ) (hψ : Measurable ψ)
    (hB : ∀ x ∈ X.dom, ∀ b ∈ Bor X.Ψ r, ψ (rmul x b) = ψ x) :
    ∫ z, ψ (cpt X x0 z) ∂muF X x0 = ∫ z, ψ (cpt X x0' z) ∂muF X x0' := by sorry
