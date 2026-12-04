-- Prove2me | Theorems.hex_89.hex_10.Thm_P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_g__dom_a5be02cd6172
-- name    : P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_g__dom_a5be02cd6172
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:56:39.290816+00:00
-- url     : https://prove2.me/theorems/8910b457-96ee-52ce-b119-35bb69b676e6
-- title:
--   P2 M Reciprocity Theory Chart Restriction G AR Up IW g  dom a5be02cd6172: P2 M Reciprocity Theory Chart Restriction G AR Up IW g  dom a5be02cd6172
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction G AR Up IW g  dom a5be02cd6172 construction uses the P2 M Reciprocity Theory Chart Restriction G AR Up IW g  dom a5be02cd6172 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/UpperBounds/InterpStatementPfP.lean#L232-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/UpperBounds/InterpStatementPfP.lean#L232-L236

import Definitions.hex_11.hex_b0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfO
import Definitions.hex_eb.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExtFStatementPfB
import Definitions.hex_50.hex_19.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfP
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.IW
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Filter
  Metric
open scoped ContDiff ENNReal Matrix
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)

theorem P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_g__dom_a5be02cd6172 (P : Frame X.Ψ r → ℂ) (Fp L : Wt X.Ψ r) (s : Fin (nd X) → Frame X.Ψ r → ℂ)
    {x : Frame X.Ψ r} (hx : x ∈ X.dom) :
    gφ X P Fp L s x = ENNReal.ofReal (‖P x‖ ^ 2 * Real.exp (-phla X Fp x)) *
      (ENNReal.ofReal (∑ k, X.pnorm L (s k) x ^ 2))⁻¹ ^ (nd X) := by sorry

alias «ReciprocityTheory».«ChartRestriction».«G».«AR».«Up».«IW».«gφ_dom» := P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_g__dom_a5be02cd6172
