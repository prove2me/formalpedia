-- Prove2me | Theorems.hex_cf.hex_7e.Thm_PositivityTheory_KCo_bx_small
-- name    : PositivityTheory.KCo.bx_small
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:56:11.676423+00:00
-- url     : https://prove2.me/theorems/cf7eb38d-b8dd-53b4-bab8-b722c4f7bca5
-- title:
--   KCo: bx small
-- statement:
--   The KCo construction uses the bx small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocallyConstantCoinvariants/PfSurj.lean#L69-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocallyConstantCoinvariants/PfSurj.lean#L69-L79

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

theorem PositivityTheory.KCo.bx_small {W : Set (S → k)} (hW : W ∈ 𝓝 (0 : S → k)) : ∃ c : k, c ≠ 0 ∧ (bx S c : Set (S → k)) ⊆ W := by sorry
