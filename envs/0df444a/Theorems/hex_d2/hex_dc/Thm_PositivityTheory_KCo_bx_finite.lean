-- Prove2me | Theorems.hex_d2.hex_dc.Thm_PositivityTheory_KCo_bx_finite
-- name    : PositivityTheory.KCo.bx_finite
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:56:56.807613+00:00
-- url     : https://prove2.me/theorems/d2dcac1c-7f27-54a8-a226-e97eb0829601
-- title:
--   KCo: bx finite
-- statement:
--   The KCo construction uses the bx finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocallyConstantCoinvariants/PfSurj.lean#L65-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocallyConstantCoinvariants/PfSurj.lean#L65-L67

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

theorem PositivityTheory.KCo.bx_finite {c : k} (c' : k) (hc : c ≠ 0) : Finite (bx S c' ⧸ (bx S c).addSubgroupOf (bx S c')) := by sorry
