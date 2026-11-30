-- Prove2me | Theorems.hex_50.hex_34.Thm_UnitaryFrameBall_Iso_TT_apply
-- name    : UnitaryFrameBall.Iso.TT_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:32:24.937634+00:00
-- url     : https://prove2.me/theorems/5034949b-fe85-5373-a842-51cf9c1bc59c
-- title:
--   Iso: TT apply
-- statement:
--   The Iso construction uses the TT apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ArcCellEmbeddings/TraceVolumeDimensionStandard.lean#L95-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ArcCellEmbeddings/TraceVolumeDimensionStandard.lean#L95-L96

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

theorem UnitaryFrameBall.Iso.TT_apply (he : ∀ i a, e i a = 1 ∨ e i a = -1) (X : suLie (fun i => Matrix.diagonal (e i))) (i : ι)
    (a c : Fin r) : (TT he X).1 i a c = ww (e i a) (e i c) * X.1 i a c := by sorry
