-- Prove2me | Theorems.hex_8d.hex_22.Thm_PositivityTheory_KCo_bx_open
-- name    : PositivityTheory.KCo.bx_open
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T03:17:17.537488+00:00
-- url     : https://prove2.me/theorems/8d22e89b-e71c-5759-8577-ae0d52e08f69
-- title:
--   KCo: bx open
-- statement:
--   The KCo construction uses the bx open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocallyConstantCoinvariants/PfSurj.lean#L59-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocallyConstantCoinvariants/PfSurj.lean#L59-L63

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

theorem PositivityTheory.KCo.bx_open {c : k} (hc : c ≠ 0) : IsOpen (bx S c : Set (S → k)) := by sorry
