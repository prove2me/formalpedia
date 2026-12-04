-- Prove2me | Theorems.hex_d4.hex_0b.Thm_PositivityTheory_ThKG_LocalRamifiedLeviRestriction_mb_mono
-- name    : PositivityTheory.ThKG.LocalRamifiedLeviRestriction.mb_mono
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:13:35.834244+00:00
-- url     : https://prove2.me/theorems/d40b0274-1bbc-5372-bde2-d68cf32738f8
-- title:
--   Local Ramified Levi Restriction: mb mono
-- statement:
--   The Local Ramified Levi Restriction construction uses the mb mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/DixmierCommutants/ExistsInvar.lean#L144-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/DixmierCommutants/ExistsInvar.lean#L144-L145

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
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {m n p : Type} [Fintype m] [Fintype n] [Fintype p]

theorem PositivityTheory.ThKG.LocalRamifiedLeviRestriction.mb_mono {a b : k} (h : valuation k a ≤ valuation k b) {A : Matrix m n k} (hA : A ∈ mb m n a) : A ∈ mb m n b := by sorry
