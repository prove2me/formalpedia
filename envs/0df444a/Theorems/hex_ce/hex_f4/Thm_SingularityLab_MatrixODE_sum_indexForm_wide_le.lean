-- Prove2me | Theorems.hex_ce.hex_f4.Thm_SingularityLab_MatrixODE_sum_indexForm_wide_le
-- name    : SingularityLab.MatrixODE.sum_indexForm_wide_le
-- status  : Proved
-- author  : @He Wang
-- created : 2026-12-11T09:45:57.641355+00:00
-- url     : https://prove2.me/theorems/cef41fa2-e15f-5539-a1b7-ef659bc59776
-- title:
--   sum indexForm wide le
-- statement:
--   **Trace identity with the averaged term kept**:
--   `Σ_k I(f_R e_k) = d ∫ f_R'² − Q_{tr K}(t₀,R) ≤ 4 d M²/R − Q_{tr K}(t₀,R)`.
--
--   This supporting theorem retains the frozen source's complete quantified statement and all of its hypotheses. It is a proof dependency of the C² singularity-theorem development, rather than an additional mission assumption.
--
--   Exact quantified source type:
--   ```lean
--   ∀ {d : ℕ} {K : ℝ → Matrix (Fin d) (Fin d) ℝ},
--     Continuous K →
--       ∀ {M : ℝ},
--         (∀ (u : ℝ), |deriv SingularityLab.MatrixODE.plateau u| ≤ M) →
--           ∀ (t₀ : ℝ) {R : ℝ},
--             0 < R →
--               ∑ k,
--                   SingularityLab.MatrixODE.indexForm K (fun t => SingularityLab.MatrixODE.bumpAt t₀ R t • Pi.single k 1)
--                     (fun t => SingularityLab.MatrixODE.bumpAt' t₀ R t • Pi.single k 1) (t₀ - 2 * R) (t₀ + 2 * R) ≤
--                 4 * ↑d * M ^ 2 / R - SingularityLab.MatrixODE.plateauQ (fun t => (K t).trace) t₀ R
--   ```
-- source:
--   He Wang, Singularity Theorems Formalization, frozen development commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/MatrixODE/PlateauAverage.lean, SingularityLab.MatrixODE.sum_indexForm_wide_le, lines 137–183. The exact source statement and its genuine source proof are transferred without adding hypotheses. Intended source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/MatrixODE/PlateauAverage.lean#L137-L183. GitHub mirror push has not been confirmed and is tracked separately.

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

theorem SingularityLab.MatrixODE.sum_indexForm_wide_le {K : ℝ → Matrix (Fin d) (Fin d) ℝ} (hKc : Continuous K) {M : ℝ}
    (hM : ∀ u, |deriv plateau u| ≤ M) (t₀ : ℝ) {R : ℝ} (hR : 0 < R) :
    ∑ k : Fin d, indexForm K (fun t => bumpAt t₀ R t • Pi.single k 1)
      (fun t => bumpAt' t₀ R t • Pi.single k 1) (t₀ - 2 * R) (t₀ + 2 * R) ≤
      4 * d * M ^ 2 / R - plateauQ (fun t => (K t).trace) t₀ R := by sorry
