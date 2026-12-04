-- Prove2me | Theorems.hex_c0.hex_76.Thm_P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_g__meas_28f6f86a9847
-- name    : P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_g__meas_28f6f86a9847
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T17:07:23.779006+00:00
-- url     : https://prove2.me/theorems/c076ec01-993e-5b6e-b532-bb0a2b40a4fc
-- title:
--   P2 M Reciprocity Theory Chart Restriction G AR Up IW g  meas 28f6f86a9847: P2 M Reciprocity Theory Chart Restriction G AR Up IW g  meas 28f6f86a9847
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction G AR Up IW g  meas 28f6f86a9847 construction uses the P2 M Reciprocity Theory Chart Restriction G AR Up IW g  meas 28f6f86a9847 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/UpperBounds/InterpStatementPfP.lean#L254-L267
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/UpperBounds/InterpStatementPfP.lean#L254-L267

import Definitions.hex_11.hex_b0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfO
import Definitions.hex_eb.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExtFStatementPfB
import Definitions.hex_50.hex_19.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfP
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

theorem P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_g__meas_28f6f86a9847 (P : Frame X.Ψ r → ℂ) (hP : ContinuousOn P X.dom) (Fp L : Wt X.Ψ r)
    (s : Fin (nd X) → Frame X.Ψ r → ℂ) (hs : ∀ k, ContinuousOn (s k) X.dom) :
    Measurable (gφ X P Fp L s) := by sorry

alias «ReciprocityTheory».«ChartRestriction».«G».«AR».«Up».«IW».«gφ_meas» := P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_g__meas_28f6f86a9847
