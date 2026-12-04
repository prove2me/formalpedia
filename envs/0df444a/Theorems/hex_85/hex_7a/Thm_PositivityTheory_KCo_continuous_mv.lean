-- Prove2me | Theorems.hex_85.hex_7a.Thm_PositivityTheory_KCo_continuous_mv
-- name    : PositivityTheory.KCo.continuous_mv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:58:28.227793+00:00
-- url     : https://prove2.me/theorems/857a08a1-724e-5a5a-a974-a78d1350bbf5
-- title:
--   KCo: continuous mv
-- statement:
--   The KCo construction uses the continuous mv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocallyConstantCoinvariants/PfSurj.lean#L129-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocallyConstantCoinvariants/PfSurj.lean#L129-L136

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
variable {n d : ℕ} (S : Finset (Fin n)) (i : Fin n)
variable {S i}

theorem PositivityTheory.KCo.continuous_mv (x : k) : Continuous fun p : (S → k) × Matrix (Fin n) (Fin d) k => mv S i x p.1 p.2 := by sorry
