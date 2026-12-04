-- Prove2me | Theorems.hex_55.hex_9e.Thm_PositivityTheory_ThKG_LocalRamifiedLeviRestriction_mb_large
-- name    : PositivityTheory.ThKG.LocalRamifiedLeviRestriction.mb_large
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:13:34.519764+00:00
-- url     : https://prove2.me/theorems/559e4789-a649-5632-8cb5-04e1fca79b00
-- title:
--   Local Ramified Levi Restriction: mb large
-- statement:
--   The Local Ramified Levi Restriction construction uses the mb large property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/DixmierCommutants/ExistsInvar.lean#L127-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/DixmierCommutants/ExistsInvar.lean#L127-L130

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

theorem PositivityTheory.ThKG.LocalRamifiedLeviRestriction.mb_large (S : Matrix m n k) : ∃ c : k, 1 ≤ valuation k c ∧ S ∈ mb m n c := by sorry
