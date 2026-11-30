-- Prove2me | Theorems.hex_83.hex_9d.Thm_PositivityTheory_Rg_Ming_idem_eq_eMat
-- name    : PositivityTheory.Rg.Ming.idem_eq_eMat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:01:54.882498+00:00
-- url     : https://prove2.me/theorems/839dd5ca-858d-5ce1-9248-5a5701ad5996
-- title:
--   Ming: idem eq e Mat
-- statement:
--   The Ming construction uses the idem eq e Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PointAveraging/MinkowskiBalls/RepInvApply.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PointAveraging/MinkowskiBalls/RepInvApply.lean#L10-L12

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_f7.hex_54.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_RepInvApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL ValuativeRel PositivityTheory.Tls2.Ming3
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Ming
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem PositivityTheory.Rg.Ming.idem_eq_eMat (r t : ℕ) : idem k r (r + t) r = GlobalTheory.GodementJacquet.eMat k r t := by sorry
