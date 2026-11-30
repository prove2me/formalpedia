-- Prove2me | Theorems.hex_6a.hex_0c.Thm_UnitaryFrameBall_Iso_ww_mul
-- name    : UnitaryFrameBall.Iso.ww_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:32:45.136143+00:00
-- url     : https://prove2.me/theorems/6a0cdf39-edc6-548f-b8b5-3cecf6b3311a
-- title:
--   Iso: ww mul
-- statement:
--   The Iso construction uses the ww mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ArcCellEmbeddings/TraceVolumeDimensionStandard.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ArcCellEmbeddings/TraceVolumeDimensionStandard.lean#L25-L26

import Definitions.hex_6c.hex_80.Def_Development_WeilBound_CoreStatements_ArcCellEmbeddings_Imports
import Definitions.hex_2f.hex_72.Def_Development_WeilBound_CoreStatements_ArcCellEmbeddings_TraceVolumeDimensionStandard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Matrix Metric Set GlobalTheory.SUVol GlobalTheory.CompanionTheory.Ar.abelian₂
open scoped ENNReal NNReal Pointwise
noncomputable section
open UnitaryFrameBall UnitaryFrameBall.Iso
variable {ι : Type} {r : ℕ}

theorem UnitaryFrameBall.Iso.ww_mul {p q : ℂ} (hp : p = 1 ∨ p = -1) (hq : q = 1 ∨ q = -1) : ww p q * ww q p = q * p := by sorry
