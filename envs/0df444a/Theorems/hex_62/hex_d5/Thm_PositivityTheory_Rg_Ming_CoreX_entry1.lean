-- Prove2me | Theorems.hex_62.hex_d5.Thm_PositivityTheory_Rg_Ming_CoreX_entry1
-- name    : PositivityTheory.Rg.Ming.CoreX.entry1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:02:43.696347+00:00
-- url     : https://prove2.me/theorems/62d5d233-f6df-5477-88e5-8b6774e7ad29
-- title:
--   Core X: entry1
-- statement:
--   The Core X construction uses the entry1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PointAveraging/MinkowskiBalls/ValLeOneOfLc.lean#L226-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PointAveraging/MinkowskiBalls/ValLeOneOfLc.lean#L226-L233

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

theorem PositivityTheory.Rg.Ming.CoreX.entry1 {c ϖ : kˣ} (hϖ : valuation k (ϖ : k) < 1) (t : k) (y : 𝒪[k])
    (h : valuation k ((c : k) * y + t) ≤ valuation k (c : k) * valuation k (ϖ : k)) :
    valuation k t ≤ valuation k (c : k) := by sorry
