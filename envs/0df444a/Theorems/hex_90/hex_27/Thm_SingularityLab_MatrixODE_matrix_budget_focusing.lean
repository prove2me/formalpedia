-- Prove2me | Theorems.hex_90.hex_27.Thm_SingularityLab_MatrixODE_matrix_budget_focusing
-- name    : SingularityLab.MatrixODE.matrix_budget_focusing
-- status  : Proved
-- author  : @He Wang
-- created : 2026-12-11T09:22:46.601477+00:00
-- url     : https://prove2.me/theorems/9027bda4-8493-59e8-bac3-9d9b1efba51c
-- title:
--   matrix budget focusing
-- statement:
--   **Budget focusing for Jacobi matrix systems** (matrix layer; `K` symmetric, arbitrary).
--   If `A(t₀)` is invertible with zero Wronskian, `θ(t₀) = −dκ`, `tr K ≥ −d a` on `[t₀,t₁]` and the
--   budget conditions hold, then `det A` vanishes somewhere in `(t₀, t₁]`.
--
--   This supporting theorem retains the frozen source's complete quantified statement and all of its hypotheses. It is a proof dependency of the C² singularity-theorem development, rather than an additional mission assumption.
--
--   Exact quantified source type:
--   ```lean
--   ∀ {d : ℕ} {A P K : ℝ → Matrix (Fin d) (Fin d) ℝ} {t₀ : ℝ} {S : Set ℝ},
--     IsOpen S →
--       IsPreconnected S →
--         ∀ {t₁ κ : ℝ} {a : ℝ → ℝ},
--           0 < d →
--             Set.Icc t₀ t₁ ⊆ S →
--               (∀ t ∈ S, SingularityLab.MatrixODE.HasMDerivAt A (P t) t) →
--                 (∀ t ∈ S, SingularityLab.MatrixODE.HasMDerivAt P (-(K t * A t)) t) →
--                   (∀ t ∈ S, (K t).transpose = K t) →
--                     ContinuousOn (fun t => (K t).trace) (Set.Icc t₀ t₁) →
--                       (A t₀).det ≠ 0 →
--                         SingularityLab.MatrixODE.wronskian (A t₀) (P t₀) = 0 →
--                           SingularityLab.MatrixODE.theta (A t₀) (P t₀) = -(↑d * κ) →
--                             ContinuousOn a (Set.Icc t₀ t₁) →
--                               (∀ t ∈ Set.Icc t₀ t₁, 0 ≤ a t) →
--                                 (∀ t ∈ Set.Icc t₀ t₁, -(↑d * a t) ≤ (K t).trace) →
--                                   ∫ (t : ℝ) in t₀..t₁, a t < κ →
--                                     1 ≤ (κ - ∫ (t : ℝ) in t₀..t₁, a t) * (t₁ - t₀) → ∃ t ∈ Set.Ioc t₀ t₁, (A t).det = 0
--   ```
-- source:
--   He Wang, Singularity Theorems Formalization, frozen development commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/MatrixODE/Amplitude.lean, SingularityLab.MatrixODE.matrix_budget_focusing, lines 116–189. The exact source statement and its genuine source proof are transferred without adding hypotheses. Intended source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/MatrixODE/Amplitude.lean#L116-L189. GitHub mirror push has not been confirmed and is tracked separately.

import Mathlib
import Definitions.hex_f9.hex_90.Def_SingularityLab_C2Context_MatrixODE_Riccati
import Definitions.hex_2e.hex_21.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude
import Definitions.hex_16.hex_7f.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.hex_e1.hex_58.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati

namespace SingularityLab
end SingularityLab
namespace SingularityLab.MatrixODE
end SingularityLab.MatrixODE
namespace SingularityLab.Scalar
end SingularityLab.Scalar
namespace SingularityLab.MatrixODE.HasMDerivAt
end SingularityLab.MatrixODE.HasMDerivAt
set_option linter.unusedSectionVars false
namespace SingularityLab.MatrixODE
end SingularityLab.MatrixODE
open SingularityLab
open SingularityLab.MatrixODE
open Matrix Finset Filter Topology Set
variable {d : ℕ}
variable {A P K : ℝ → Matrix (Fin d) (Fin d) ℝ} {t₀ t : ℝ}

theorem SingularityLab.MatrixODE.matrix_budget_focusing {S : Set ℝ} (hSo : IsOpen S) (hSc : IsPreconnected S)
    {t₁ κ : ℝ} {a : ℝ → ℝ} (hd : 0 < d) (hsub : Icc t₀ t₁ ⊆ S)
    (hA : ∀ t ∈ S, HasMDerivAt A (P t) t) (hP : ∀ t ∈ S, HasMDerivAt P (-(K t * A t)) t)
    (hK : ∀ t ∈ S, (K t)ᵀ = K t) (hKc : ContinuousOn (fun t => (K t).trace) (Icc t₀ t₁))
    (h0 : (A t₀).det ≠ 0) (hW0 : wronskian (A t₀) (P t₀) = 0)
    (hθ0 : theta (A t₀) (P t₀) = -(d * κ))
    (ha_cont : ContinuousOn a (Icc t₀ t₁)) (ha_nonneg : ∀ t ∈ Icc t₀ t₁, 0 ≤ a t)
    (hRic : ∀ t ∈ Icc t₀ t₁, -(d * a t) ≤ (K t).trace)
    (hbudget : ∫ t in t₀..t₁, a t < κ) (hlen : 1 ≤ (κ - ∫ t in t₀..t₁, a t) * (t₁ - t₀)) :
    ∃ t ∈ Ioc t₀ t₁, (A t).det = 0 := by sorry
