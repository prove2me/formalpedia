-- Prove2me | Theorems.hex_a8.hex_07.Thm_UnitaryFrameBall_Iso_trForm_TT
-- name    : UnitaryFrameBall.Iso.trForm_TT
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:32:46.096488+00:00
-- url     : https://prove2.me/theorems/a8077c4c-ff0d-5c15-81d2-e6f3746f9f46
-- title:
--   Iso: tr Form TT
-- statement:
--   The Iso construction uses the tr Form TT property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ArcCellEmbeddings/TraceVolumeDimensionStandard.lean#L110-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ArcCellEmbeddings/TraceVolumeDimensionStandard.lean#L110-L117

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
variable {e : ι → Fin r → ℂ}

theorem UnitaryFrameBall.Iso.trForm_TT [Fintype ι] (he : ∀ i a, e i a = 1 ∨ e i a = -1) (X Y : suLie (fun i => Matrix.diagonal (e i))) :
    trForm (TT he X).1 (TT he Y).1 = trForm X.1 (theta he Y).1 := by sorry
