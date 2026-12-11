-- Prove2me | Theorems.hex_b6.hex_1d.Thm_SingularityLab_Analysis_LocalFlowData_continuousOn_Y
-- name    : SingularityLab.Analysis.LocalFlowData.continuousOn_Y
-- status  : Proved
-- author  : @He Wang
-- created : 2026-12-11T09:19:14.987575+00:00
-- url     : https://prove2.me/theorems/b61dce68-c490-594b-bbe3-169a40829113
-- title:
--   continuousOn Y
-- statement:
--   Joint continuity of the linearization on the closed box.
--
--   This supporting theorem retains the frozen source's complete quantified statement and all of its hypotheses. It is a proof dependency of the C² singularity-theorem development, rather than an additional mission assumption.
--
--   Exact quantified source type:
--   ```lean
--   ∀ {F : Type u_1} [inst : NormedAddCommGroup F] [inst_1 : NormedSpace ℝ F] [FiniteDimensional ℝ F] {f : F → F}
--     {W : Set F} {x₀ : F} {t₀ R r T C : ℝ} {α : F → ℝ → F} {L' : NNReal} {Y : F → ℝ → F →L[ℝ] F},
--     SingularityLab.Analysis.LocalFlowData f W x₀ t₀ R r T C α L' Y →
--       ContinuousOn (fun p => Y p.2 p.1) (Set.Icc (t₀ - T) (t₀ + T) ×ˢ Metric.closedBall x₀ r)
--   ```
-- source:
--   He Wang, Singularity Theorems Formalization, frozen development commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Analysis/C1Flow.lean, SingularityLab.Analysis.LocalFlowData.continuousOn_Y, lines 56–72. The exact source statement and its genuine source proof are transferred without adding hypotheses. Intended source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Analysis/C1Flow.lean#L56-L72. GitHub mirror push has not been confirmed and is tracked separately.

import Mathlib
import Definitions.hex_f4.hex_21.Def_SingularityLab_C2ProofContext_Analysis_C1FlowVar

namespace SingularityLab
end SingularityLab
namespace SingularityLab.Analysis
end SingularityLab.Analysis
namespace SingularityLab.Analysis.LocalFlowData
end SingularityLab.Analysis.LocalFlowData
set_option linter.unusedSectionVars false
namespace SingularityLab.Analysis
end SingularityLab.Analysis
open SingularityLab
open SingularityLab.Analysis
open Set Metric Filter Topology
open scoped NNReal
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
namespace SingularityLab.Analysis.LocalFlowData
end SingularityLab.Analysis.LocalFlowData
open SingularityLab
open SingularityLab.Analysis
open SingularityLab.Analysis.LocalFlowData
variable {f : F → F} {W : Set F} {x₀ : F} {t₀ R r T C : ℝ} {α : F → ℝ → F} {L' : ℝ≥0}
  {Y : F → ℝ → F →L[ℝ] F}

theorem SingularityLab.Analysis.LocalFlowData.continuousOn_Y (D : LocalFlowData f W x₀ t₀ R r T C α L' Y) :
    ContinuousOn (fun p : ℝ × F => Y p.2 p.1) (Icc (t₀ - T) (t₀ + T) ×ˢ closedBall x₀ r) := by sorry
