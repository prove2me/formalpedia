-- Prove2me | Theorems.hex_58.hex_8c.Thm_PositivityTheory_KCo_mv_one
-- name    : PositivityTheory.KCo.mv_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:01:00.971492+00:00
-- url     : https://prove2.me/theorems/588c117b-e3c1-59cd-9ca0-afb6b4064dcb
-- title:
--   KCo: mv one
-- statement:
--   The KCo construction uses the mv one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocallyConstantCoinvariants/PfSurj.lean#L127-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocallyConstantCoinvariants/PfSurj.lean#L127-L127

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

theorem PositivityTheory.KCo.mv_one (Y : Matrix (Fin n) (Fin d) k) : mv S i 1 0 Y = Y := by sorry
