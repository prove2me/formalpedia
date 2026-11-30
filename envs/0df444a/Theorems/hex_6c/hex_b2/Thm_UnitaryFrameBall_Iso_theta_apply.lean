-- Prove2me | Theorems.hex_6c.hex_b2.Thm_UnitaryFrameBall_Iso_theta_apply
-- name    : UnitaryFrameBall.Iso.theta_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:32:28.834001+00:00
-- url     : https://prove2.me/theorems/6cb28e95-76b9-5c34-a1c6-d1bf444087c3
-- title:
--   Iso: theta apply
-- statement:
--   The Iso construction uses the theta apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ArcCellEmbeddings/TraceVolumeDimensionStandard.lean#L102-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ArcCellEmbeddings/TraceVolumeDimensionStandard.lean#L102-L103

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

theorem UnitaryFrameBall.Iso.theta_apply (he : ∀ i a, e i a = 1 ∨ e i a = -1) (X : suLie (fun i => Matrix.diagonal (e i))) (i : ι)
    (a c : Fin r) : (theta he X).1 i a c = e i a * e i c * X.1 i a c := by sorry
