-- Prove2me | Theorems.hex_5a.hex_eb.Thm_PositivityTheory_Rg_Ming_CoreX_avg_zero
-- name    : PositivityTheory.Rg.Ming.CoreX.avg_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:02:53.52921+00:00
-- url     : https://prove2.me/theorems/5aebfca9-2ab6-5dff-9da0-0d1177dab6a9
-- title:
--   Core X: avg zero
-- statement:
--   The Core X construction uses the avg zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PointAveraging/MinkowskiBalls/ValLeOneOfLc.lean#L349-L376
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PointAveraging/MinkowskiBalls/ValLeOneOfLc.lean#L349-L376

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_e9.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HermitianFormNormSqLeReMulReStatement
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_32.hex_f1.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_ValLeOneOfLc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory PositivityTheory.Tls2.Ming3 GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL ValuativeRel
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Ming PositivityTheory.Rg.Ming.CoreX
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem PositivityTheory.Rg.Ming.CoreX.avg_zero {G : Type} [Group G] {V : Type} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ G V) (hσ : IsUnitarisable σ) {ι : Type} [Fintype ι] (g : ι → G) (s : ℂ)
    (hs : (Fintype.card ι : ℝ) < ‖s‖) (v : V) (hv : v = ∑ i, s⁻¹ • σ (g i) v) : v = 0 := by sorry
