-- Prove2me | Theorems.hex_c5.hex_3a.Thm_PositivityTheory_KCo_bx_compact
-- name    : PositivityTheory.KCo.bx_compact
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T02:56:29.645022+00:00
-- url     : https://prove2.me/theorems/c53a087d-81f0-5054-863e-a694ce37ed56
-- title:
--   KCo: bx compact
-- statement:
--   The KCo construction uses the bx compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocallyConstantCoinvariants/PfSurj.lean#L53-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocallyConstantCoinvariants/PfSurj.lean#L53-L57

import Definitions.hex_e6.hex_f0.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_RightOnto
import Definitions.hex_2b.hex_21.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfSurj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KCo
open GlobalTheory.WeilM GlobalTheory.SplitFlip Matrix ValuativeRel Topology
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {S : Type} [Fintype S]

theorem PositivityTheory.KCo.bx_compact (c : k) : IsCompact (bx S c : Set (S → k)) := by sorry
