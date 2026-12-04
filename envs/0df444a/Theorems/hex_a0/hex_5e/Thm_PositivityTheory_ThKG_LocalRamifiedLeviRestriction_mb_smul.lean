-- Prove2me | Theorems.hex_a0.hex_5e.Thm_PositivityTheory_ThKG_LocalRamifiedLeviRestriction_mb_smul
-- name    : PositivityTheory.ThKG.LocalRamifiedLeviRestriction.mb_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:13:49.649553+00:00
-- url     : https://prove2.me/theorems/a05ed327-910d-516f-afe2-019bc5b7f3ef
-- title:
--   Local Ramified Levi Restriction: mb smul
-- statement:
--   The Local Ramified Levi Restriction construction uses the mb smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/DixmierCommutants/ExistsInvar.lean#L147-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/DixmierCommutants/ExistsInvar.lean#L147-L149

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

theorem PositivityTheory.ThKG.LocalRamifiedLeviRestriction.mb_smul {a b : k} (h : valuation k a ≤ 1) {A : Matrix m n k} (hA : A ∈ mb m n b) : a • A ∈ mb m n b := by sorry
