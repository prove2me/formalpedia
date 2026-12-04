-- Prove2me | Theorems.hex_da.hex_5a.Thm_PositivityTheory_ThKG_LocalRamifiedLeviRestriction_mb_compact
-- name    : PositivityTheory.ThKG.LocalRamifiedLeviRestriction.mb_compact
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T03:31:31.221089+00:00
-- url     : https://prove2.me/theorems/da5a8f1f-7d80-50c5-a5f3-7687c60c3c44
-- title:
--   Local Ramified Levi Restriction: mb compact
-- statement:
--   The Local Ramified Levi Restriction construction uses the mb compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/DixmierCommutants/ExistsInvar.lean#L117-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/DixmierCommutants/ExistsInvar.lean#L117-L121

import Definitions.hex_2b.hex_21.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfSurj
import Definitions.hex_b4.hex_94.Def_Development_WeilBound_ThetaLifts_LocalTheory_DixmierCommutants_ExistsInvar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.LocalRamifiedLeviRestriction
open GlobalTheory.WeilM Filter Topology ValuativeRel Matrix PositivityTheory.KCo
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {m n p : Type} [Fintype m] [Fintype n] [Fintype p]

theorem PositivityTheory.ThKG.LocalRamifiedLeviRestriction.mb_compact (c : k) : IsCompact (mb m n c : Set (Matrix m n k)) := by sorry
