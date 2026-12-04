-- Prove2me | Theorems.hex_53.hex_df.Thm_PositivityTheory_ThKG_LocalRamifiedLeviRestriction_hV_mat
-- name    : PositivityTheory.ThKG.LocalRamifiedLeviRestriction.hV_mat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T03:37:54.381912+00:00
-- url     : https://prove2.me/theorems/53df302c-a4ff-51b4-b589-2dd1e8d4a0ad
-- title:
--   Local Ramified Levi Restriction: h V mat
-- statement:
--   The Local Ramified Levi Restriction construction uses the h V mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/DixmierCommutants/ExistsInvar.lean#L132-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/DixmierCommutants/ExistsInvar.lean#L132-L135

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

theorem PositivityTheory.ThKG.LocalRamifiedLeviRestriction.hV_mat : ∀ W ∈ 𝓝 (0 : Matrix m n k), ∃ H : AddSubgroup (Matrix m n k), IsOpen (H : Set (Matrix m n k)) ∧
    IsCompact (H : Set (Matrix m n k)) ∧ (H : Set (Matrix m n k)) ⊆ W := by sorry
