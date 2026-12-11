-- Prove2me | Theorems.hex_49.hex_19.Thm_SingularityLab_Analysis_exists_c1_flow
-- name    : SingularityLab.Analysis.exists_c1_flow
-- status  : Proved
-- author  : @He Wang
-- created : 2026-12-11T09:19:31.523258+00:00
-- url     : https://prove2.me/theorems/49190114-63fc-580e-b3d0-3321252b4227
-- title:
--   exists c1 flow
-- statement:
--   **Common local `C¹` flow** of a `C¹` vector field (all conclusions on one common box).
--
--   This supporting theorem retains the frozen source's complete quantified statement and all of its hypotheses. It is a proof dependency of the C² singularity-theorem development, rather than an additional mission assumption.
--
--   Exact quantified source type:
--   ```lean
--   ∀ {F : Type u_1} [inst : NormedAddCommGroup F] [inst_1 : NormedSpace ℝ F] [FiniteDimensional ℝ F] {f : F → F}
--     {W : Set F},
--     IsOpen W →
--       ContDiffOn ℝ 1 f W →
--         ∀ {x₀ : F},
--           x₀ ∈ W →
--             ∀ (t₀ : ℝ),
--               ∃ ε > 0,
--                 ∃ V,
--                   IsOpen V ∧
--                     x₀ ∈ V ∧
--                       V ⊆ W ∧
--                         ∃ Φ,
--                           (∀ z ∈ V, Φ (t₀, z) = z) ∧
--                             (∀ z ∈ V,
--                                 ∀ t ∈ Set.Ioo (t₀ - ε) (t₀ + ε),
--                                   Φ (t, z) ∈ W ∧ HasDerivAt (fun τ => Φ (τ, z)) (f (Φ (t, z))) t) ∧
--                               ContDiffOn ℝ 1 Φ (Set.Ioo (t₀ - ε) (t₀ + ε) ×ˢ V) ∧
--                                 (∀ z ∈ V,
--                                     ∀ (σ : ℝ → F) (J : Set ℝ),
--                                       IsOpen J →
--                                         IsPreconnected J →
--                                           t₀ ∈ J →
--                                             σ t₀ = z →
--                                               (∀ t ∈ J, HasDerivAt σ (f (σ t)) t) →
--                                                 Set.EqOn σ (fun t => Φ (t, z)) (J ∩ Set.Ioo (t₀ - ε) (t₀ + ε))) ∧
--                                   (∀ z ∈ V,
--                                       ∀ t ∈ Set.Ioo (t₀ - ε) (t₀ + ε),
--                                         HasFDerivAt (fun q => Φ (t, q)) (fderiv ℝ (fun q => Φ (t, q)) z) z) ∧
--                                     ContinuousOn (fun p => fderiv ℝ (fun q => Φ (p.1, q)) p.2)
--                                         (Set.Ioo (t₀ - ε) (t₀ + ε) ×ˢ V) ∧
--                                       (∀ z ∈ V, fderiv ℝ (fun q => Φ (t₀, q)) z = ContinuousLinearMap.id ℝ F) ∧
--                                         (∀ z ∈ V,
--                                             ∀ t ∈ Set.Ioo (t₀ - ε) (t₀ + ε),
--                                               ∀ (h : F),
--                                                 HasDerivAt (fun τ => (fderiv ℝ (fun q => Φ (τ, q)) z) h)
--                                                   ((fderiv ℝ f (Φ (t, z))) ((fderiv ℝ (fun q => Φ (t, q)) z) h)) t) ∧
--                                           ∀ p ∈ Set.Ioo (t₀ - ε) (t₀ + ε) ×ˢ V,
--                                             HasFDerivAt Φ (fderiv ℝ Φ p) p ∧
--                                               ∀ (δ : ℝ) (h : F),
--                                                 (fderiv ℝ Φ p) (δ, h) =
--                                                   δ • f (Φ p) + (fderiv ℝ (fun q => Φ (p.1, q)) p.2) h
--   ```
-- source:
--   He Wang, Singularity Theorems Formalization, frozen development commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Analysis/C1Flow.lean, SingularityLab.Analysis.exists_c1_flow, lines 222–278. The exact source statement and its genuine source proof are transferred without adding hypotheses. Intended source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Analysis/C1Flow.lean#L222-L278. GitHub mirror push has not been confirmed and is tracked separately.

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

theorem SingularityLab.Analysis.exists_c1_flow {f : F → F} {W : Set F} (hW : IsOpen W) (hf : ContDiffOn ℝ 1 f W)
    {x₀ : F} (hx₀ : x₀ ∈ W) (t₀ : ℝ) :
    ∃ ε > (0 : ℝ), ∃ V : Set F, IsOpen V ∧ x₀ ∈ V ∧ V ⊆ W ∧ ∃ Φ : ℝ × F → F,
      (∀ z ∈ V, Φ (t₀, z) = z) ∧
      (∀ z ∈ V, ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε),
        Φ (t, z) ∈ W ∧ HasDerivAt (fun τ => Φ (τ, z)) (f (Φ (t, z))) t) ∧
      ContDiffOn ℝ 1 Φ (Ioo (t₀ - ε) (t₀ + ε) ×ˢ V) ∧
      (∀ z ∈ V, ∀ (σ : ℝ → F) (J : Set ℝ), IsOpen J → IsPreconnected J → t₀ ∈ J →
        σ t₀ = z → (∀ t ∈ J, HasDerivAt σ (f (σ t)) t) →
        EqOn σ (fun t => Φ (t, z)) (J ∩ Ioo (t₀ - ε) (t₀ + ε))) ∧
      (∀ z ∈ V, ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε),
        HasFDerivAt (fun q => Φ (t, q)) (fderiv ℝ (fun q => Φ (t, q)) z) z) ∧
      ContinuousOn (fun p : ℝ × F => fderiv ℝ (fun q => Φ (p.1, q)) p.2)
        (Ioo (t₀ - ε) (t₀ + ε) ×ˢ V) ∧
      (∀ z ∈ V, fderiv ℝ (fun q => Φ (t₀, q)) z = ContinuousLinearMap.id ℝ F) ∧
      (∀ z ∈ V, ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), ∀ h : F,
        HasDerivAt (fun τ => fderiv ℝ (fun q => Φ (τ, q)) z h)
          (fderiv ℝ f (Φ (t, z)) (fderiv ℝ (fun q => Φ (t, q)) z h)) t) ∧
      (∀ p ∈ Ioo (t₀ - ε) (t₀ + ε) ×ˢ V, HasFDerivAt Φ (fderiv ℝ Φ p) p ∧
        ∀ (δ : ℝ) (h : F), fderiv ℝ Φ p (δ, h) = δ • f (Φ p) + fderiv ℝ (fun q => Φ (p.1, q)) p.2 h) := by sorry
