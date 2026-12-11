-- Prove2me | Theorems.hex_5a.hex_bf.Thm_SingularityLab_Analysis_exists_localFlowData
-- name    : SingularityLab.Analysis.exists_localFlowData
-- status  : Proved
-- author  : @He Wang
-- created : 2026-12-11T09:19:42.85492+00:00
-- url     : https://prove2.me/theorems/5abfeb68-9164-5f25-8105-348e689d3035
-- title:
--   exists localFlowData
-- statement:
--   Existence of the bundle: the common local flow and its linearization along every solution.
--
--   This supporting theorem retains the frozen source's complete quantified statement and all of its hypotheses. It is a proof dependency of the C² singularity-theorem development, rather than an additional mission assumption.
--
--   Exact quantified source type:
--   ```lean
--   ∀ {F : Type u_1} [inst : NormedAddCommGroup F] [inst_1 : NormedSpace ℝ F] [FiniteDimensional ℝ F] {f : F → F}
--     {W : Set F},
--     IsOpen W →
--       ContDiffOn ℝ 1 f W →
--         ∀ {x₀ : F}, x₀ ∈ W → ∀ (t₀ : ℝ), ∃ R r T C α L' Y, SingularityLab.Analysis.LocalFlowData f W x₀ t₀ R r T C α L' Y
--   ```
-- source:
--   He Wang, Singularity Theorems Formalization, frozen development commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Analysis/C1FlowVar.lean, SingularityLab.Analysis.exists_localFlowData, lines 52–81. The exact source statement and its genuine source proof are transferred without adding hypotheses. Intended source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Analysis/C1FlowVar.lean#L52-L81. GitHub mirror push has not been confirmed and is tracked separately.

import Mathlib
import Definitions.hex_f4.hex_21.Def_SingularityLab_C2ProofContext_Analysis_C1FlowVar

namespace SingularityLab
end SingularityLab
namespace SingularityLab.Analysis
end SingularityLab.Analysis
set_option linter.unusedSectionVars false
namespace SingularityLab.Analysis
end SingularityLab.Analysis
open SingularityLab
open SingularityLab.Analysis
open Set Metric Filter Topology
open scoped NNReal
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem SingularityLab.Analysis.exists_localFlowData {f : F → F} {W : Set F} (hW : IsOpen W) (hf : ContDiffOn ℝ 1 f W)
    {x₀ : F} (hx₀ : x₀ ∈ W) (t₀ : ℝ) :
    ∃ (R r T C : ℝ) (α : F → ℝ → F) (L' : ℝ≥0) (Y : F → ℝ → F →L[ℝ] F),
      LocalFlowData f W x₀ t₀ R r T C α L' Y := by sorry
