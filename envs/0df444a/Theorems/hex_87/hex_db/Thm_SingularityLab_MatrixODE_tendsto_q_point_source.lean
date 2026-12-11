-- Prove2me | Theorems.hex_87.hex_db.Thm_SingularityLab_MatrixODE_tendsto_q_point_source
-- name    : SingularityLab.MatrixODE.tendsto_q_point_source
-- status  : Proved
-- author  : @He Wang
-- created : 2026-12-11T09:45:57.972487+00:00
-- url     : https://prove2.me/theorems/87db9152-6ef6-5bc7-b506-1f69d9e58d92
-- title:
--   tendsto q point source
-- statement:
--   `⟨B V, V⟩ → 0` at a point source (`A(a) = 0`, `A'(a) = I`) for a test field with `V(a) = 0`.
--
--   This supporting theorem retains the frozen source's complete quantified statement and all of its hypotheses. It is a proof dependency of the C² singularity-theorem development, rather than an additional mission assumption.
--
--   Exact quantified source type:
--   ```lean
--   ∀ {d : ℕ} {V : ℝ → Fin d → ℝ} {A P K : ℝ → Matrix (Fin d) (Fin d) ℝ} {S : Set ℝ} {V' : ℝ → Fin d → ℝ} {a b : ℝ},
--     a < b →
--       Set.Icc a b ⊆ S →
--         (∀ t ∈ S, SingularityLab.MatrixODE.HasMDerivAt A (P t) t) →
--           (∀ t ∈ S, SingularityLab.MatrixODE.HasMDerivAt P (-(K t * A t)) t) →
--             A a = 0 →
--               P a = 1 →
--                 (∀ t ∈ Set.Ioc a b, (A t).det ≠ 0) →
--                   (∀ t ∈ Set.Icc a b, SingularityLab.MatrixODE.HasVDerivAt V (V' t) t) →
--                     V a = 0 →
--                       Filter.Tendsto (fun t => (SingularityLab.MatrixODE.expTensor (A t) (P t)).mulVec (V t) ⬝ᵥ V t)
--                         (nhdsWithin a (Set.Ioi a)) (nhds 0)
--   ```
-- source:
--   He Wang, Singularity Theorems Formalization, frozen development commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/MatrixODE/IndexForm.lean, SingularityLab.MatrixODE.tendsto_q_point_source, lines 180–228. The exact source statement and its genuine source proof are transferred without adding hypotheses. Intended source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/MatrixODE/IndexForm.lean#L180-L228. GitHub mirror push has not been confirmed and is tracked separately.

import Mathlib
import Definitions.hex_f9.hex_90.Def_SingularityLab_C2Context_MatrixODE_Riccati
import Definitions.hex_2e.hex_21.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude
import Definitions.hex_16.hex_7f.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.hex_71.hex_00.Def_SingularityLab_C2ProofContext_MatrixODE_IndexForm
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
open Matrix Finset Filter Topology Set MeasureTheory intervalIntegral
variable {d : ℕ}
variable {V W : ℝ → Fin d → ℝ} {V' W' : Fin d → ℝ} {t : ℝ}
variable {A P K : ℝ → Matrix (Fin d) (Fin d) ℝ}
variable {S : Set ℝ} {V' : ℝ → Fin d → ℝ} {a b : ℝ}

theorem SingularityLab.MatrixODE.tendsto_q_point_source (hab : a < b) (hsub : Icc a b ⊆ S)
    (hA : ∀ t ∈ S, HasMDerivAt A (P t) t) (hP : ∀ t ∈ S, HasMDerivAt P (-(K t * A t)) t)
    (hAa : A a = 0) (hPa : P a = 1) (hdet : ∀ t ∈ Ioc a b, (A t).det ≠ 0)
    (hV : ∀ t ∈ Icc a b, HasVDerivAt V (V' t) t) (hVa : V a = 0) :
    Tendsto (fun t => (expTensor (A t) (P t) *ᵥ V t) ⬝ᵥ V t) (𝓝[>] a) (𝓝 0) := by sorry
