-- Prove2me | Theorems.hex_7e.hex_d5.Thm_PositivityTheory_KCo_mv_mv
-- name    : PositivityTheory.KCo.mv_mv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T02:57:35.34461+00:00
-- url     : https://prove2.me/theorems/7ed57c85-3615-55cc-8a49-2c26df3865ff
-- title:
--   KCo: mv mv
-- statement:
--   The KCo construction uses the mv mv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocallyConstantCoinvariants/PfSurj.lean#L119-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocallyConstantCoinvariants/PfSurj.lean#L119-L124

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
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem PositivityTheory.KCo.mv_mv (hi : i ∉ S) (x y : k) (a b : S → k) (Y : Matrix (Fin n) (Fin d) k) :
    mv S i x a (mv S i y b Y) = mv S i (x * y) (x • b + a) Y := by sorry
