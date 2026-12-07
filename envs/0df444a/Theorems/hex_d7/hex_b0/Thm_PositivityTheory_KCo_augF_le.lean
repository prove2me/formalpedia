-- Prove2me | Theorems.hex_d7.hex_b0.Thm_PositivityTheory_KCo_augF_le
-- name    : PositivityTheory.KCo.augF_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:21:37.34325+00:00
-- url     : https://prove2.me/theorems/d7b0d3ef-0d60-5d20-8420-c3c6d998b5f7
-- title:
--   KCo: aug F le
-- statement:
--   The KCo construction uses the aug F le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocallyConstantCoinvariants/FullOfSoLoc.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocallyConstantCoinvariants/FullOfSoLoc.lean#L21-L22

import Definitions.hex_85.hex_24.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_ExistsFull
import Definitions.hex_67.hex_b1.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_ExistsExtZ
import Definitions.hex_8f.hex_9f.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_SoStatement
import Definitions.hex_2b.hex_21.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfSurj
import Definitions.hex_b2.hex_99.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_ContinuousFinId
import Definitions.hex_06.hex_a7.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_CartanConj
import Definitions.hex_e1.hex_11.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_FullOfSoLoc
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.IndefiniteRowSideFullHecke.OpenClosedSequences GlobalTheory.RankStrataProof GlobalTheory.CompanionTheory.ThetaGLLen Matrix Topology GlobalTheory.SplitFlip
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n d : ℕ}

theorem PositivityTheory.KCo.augF_le {ν α : kˣ →* ℂˣ} : augF n d ν α ≤ aug n d ν α := by sorry
