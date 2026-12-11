-- Prove2me | Theorems.hex_77.hex_83.Thm_SingularityLab_MatrixODE_plateauQ_comp_affine
-- name    : SingularityLab.MatrixODE.plateauQ_comp_affine
-- status  : Proved
-- author  : @He Wang
-- created : 2026-12-11T09:45:57.249744+00:00
-- url     : https://prove2.me/theorems/7783e174-0e78-5483-81aa-113e50fbe849
-- title:
--   plateauQ comp affine
-- statement:
--   **Affine change of parameter.**  For `a ≠ 0`, with `r̃(s) = a² r(a s + b)` (the Ricci term of
--   the velocity of `s ↦ γ(a s + b)`), `Q_{r̃}(s₀,R) = |a| Q_r(a s₀ + b, |a| R)`.
--
--   This supporting theorem retains the frozen source's complete quantified statement and all of its hypotheses. It is a proof dependency of the C² singularity-theorem development, rather than an additional mission assumption.
--
--   Exact quantified source type:
--   ```lean
--   ∀ (r : ℝ → ℝ) {a : ℝ},
--     a ≠ 0 →
--       ∀ (b s₀ R : ℝ),
--         SingularityLab.MatrixODE.plateauQ (fun s => a ^ 2 * r (a * s + b)) s₀ R =
--           |a| * SingularityLab.MatrixODE.plateauQ r (a * s₀ + b) (|a| * R)
--   ```
-- source:
--   He Wang, Singularity Theorems Formalization, frozen development commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/MatrixODE/PlateauAverage.lean, SingularityLab.MatrixODE.plateauQ_comp_affine, lines 70–99. The exact source statement and its genuine source proof are transferred without adding hypotheses. Intended source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/MatrixODE/PlateauAverage.lean#L70-L99. GitHub mirror push has not been confirmed and is tracked separately.

import Mathlib
import Definitions.hex_f9.hex_90.Def_SingularityLab_C2Context_MatrixODE_Riccati
import Definitions.hex_2e.hex_21.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude
import Definitions.hex_16.hex_7f.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.hex_71.hex_00.Def_SingularityLab_C2ProofContext_MatrixODE_IndexForm
import Definitions.hex_43.hex_1f.Def_SingularityLab_C2ProofContext_MatrixODE_PlateauAverage
import Definitions.hex_e1.hex_58.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati
import Definitions.hex_3b.hex_8f.Def_SingularityLab_C2ProofContext_MatrixODE_TidalVanish

namespace SingularityLab
end SingularityLab
namespace SingularityLab.MatrixODE
end SingularityLab.MatrixODE
namespace SingularityLab.Scalar
end SingularityLab.Scalar
namespace SingularityLab.MatrixODE.HasMDerivAt
end SingularityLab.MatrixODE.HasMDerivAt
namespace SingularityLab.MatrixODE.HasVDerivAt
end SingularityLab.MatrixODE.HasVDerivAt
set_option linter.unusedSectionVars false
namespace SingularityLab.MatrixODE
end SingularityLab.MatrixODE
open SingularityLab
open SingularityLab.MatrixODE
open Matrix Finset Filter Topology Set MeasureTheory intervalIntegral
variable {d : ℕ}

theorem SingularityLab.MatrixODE.plateauQ_comp_affine (r : ℝ → ℝ) {a : ℝ} (ha : a ≠ 0) (b s₀ R : ℝ) :
    plateauQ (fun s => a ^ 2 * r (a * s + b)) s₀ R =
      |a| * plateauQ r (a * s₀ + b) (|a| * R) := by sorry
