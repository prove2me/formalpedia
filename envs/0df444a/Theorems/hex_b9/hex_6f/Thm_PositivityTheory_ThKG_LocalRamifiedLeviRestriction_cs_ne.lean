-- Prove2me | Theorems.hex_b9.hex_6f.Thm_PositivityTheory_ThKG_LocalRamifiedLeviRestriction_cs_ne
-- name    : PositivityTheory.ThKG.LocalRamifiedLeviRestriction.cs_ne
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T03:31:25.109511+00:00
-- url     : https://prove2.me/theorems/b96fb457-0147-5a27-af82-588ce225a7ef
-- title:
--   Local Ramified Levi Restriction: cs ne
-- statement:
--   The Local Ramified Levi Restriction construction uses the cs ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/DixmierCommutants/ExistsInvar.lean#L64-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/DixmierCommutants/ExistsInvar.lean#L64-L66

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
variable {V : Type} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [T2Space V]

theorem PositivityTheory.ThKG.LocalRamifiedLeviRestriction.cs_ne {H : AddSubgroup V} {x y : V} (h : cs H x y ≠ 0) : y - x ∈ H := by sorry
