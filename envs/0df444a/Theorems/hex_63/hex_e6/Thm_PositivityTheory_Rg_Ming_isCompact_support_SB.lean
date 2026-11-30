-- Prove2me | Theorems.hex_63.hex_e6.Thm_PositivityTheory_Rg_Ming_isCompact_support_SB
-- name    : PositivityTheory.Rg.Ming.isCompact_support_SB
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:01:39.346147+00:00
-- url     : https://prove2.me/theorems/63e6962d-1363-5704-aff4-bba69fee22c7
-- title:
--   Ming: is Compact support SB
-- statement:
--   The Ming construction uses the is Compact support SB property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PointAveraging/MinkowskiBalls/IsCompactSupportSB.lean#L20-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PointAveraging/MinkowskiBalls/IsCompactSupportSB.lean#L20-L28

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_1b.hex_4e.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_IsCompactSupportSB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.SplitWeil ValuativeRel PositivityTheory.Tls2.Ming3
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Ming
set_option linter.unusedSectionVars false
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n r : ℕ}

theorem PositivityTheory.Rg.Ming.isCompact_support_SB (Φ : SB (Matrix (Fin n) (Fin r) k)) :
    IsCompact (Function.support Φ.1) := by sorry
