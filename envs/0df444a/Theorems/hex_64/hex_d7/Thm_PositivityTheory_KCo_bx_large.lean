-- Prove2me | Theorems.hex_64.hex_d7.Thm_PositivityTheory_KCo_bx_large
-- name    : PositivityTheory.KCo.bx_large
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T02:56:27.686917+00:00
-- url     : https://prove2.me/theorems/64d77d92-737f-510a-8784-05129661a14a
-- title:
--   KCo: bx large
-- statement:
--   The KCo construction uses the bx large property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocallyConstantCoinvariants/PfSurj.lean#L81-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocallyConstantCoinvariants/PfSurj.lean#L81-L102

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

theorem PositivityTheory.KCo.bx_large {L : Set (S → k)} (hL : IsCompact L) : ∃ c : k, c ≠ 0 ∧ L ⊆ bx S c := by sorry
