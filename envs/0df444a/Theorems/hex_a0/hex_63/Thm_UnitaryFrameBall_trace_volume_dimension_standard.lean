-- Prove2me | Theorems.hex_a0.hex_63.Thm_UnitaryFrameBall_trace_volume_dimension_standard
-- name    : UnitaryFrameBall.trace_volume_dimension_standard
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:32:36.808131+00:00
-- url     : https://prove2.me/theorems/a06393db-94ad-59fc-aaf3-e4bac3c7c5d4
-- title:
--   Unitary Frame Ball: trace volume dimension standard
-- statement:
--   The Unitary Frame Ball construction uses the trace volume dimension standard property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ArcCellEmbeddings/TraceVolumeDimensionStandard.lean#L122-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ArcCellEmbeddings/TraceVolumeDimensionStandard.lean#L122-L158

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
open UnitaryFrameBall.Iso UnitaryFrameBall.Tr

theorem UnitaryFrameBall.trace_volume_dimension_standard : ∀ (ι : Type) [Fintype ι] (r : ℕ) (H : ι → Matrix (Fin r) (Fin r) ℂ), (∀ i, IsSignMat (H i)) → ∀ (n : ℕ) (b : Module.Basis (Fin n) ℝ (suLie H)), n ≤ 2 * r ^ 2 * Fintype.card ι ∧ ∃ b₀ : Module.Basis (Fin n) ℝ (suLie (fun _ : ι => (1 : Matrix (Fin r) (Fin r) ℂ))), ∀ ρ : ℝ, trVol b (lieBall H ρ) = trVol b₀ (lieBall (fun _ : ι => (1 : Matrix (Fin r) (Fin r) ℂ)) ρ) := by sorry
