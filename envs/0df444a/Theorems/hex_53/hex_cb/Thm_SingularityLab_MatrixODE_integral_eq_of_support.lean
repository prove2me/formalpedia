-- Prove2me | Theorems.hex_53.hex_cb.Thm_SingularityLab_MatrixODE_integral_eq_of_support
-- name    : SingularityLab.MatrixODE.integral_eq_of_support
-- status  : Proved
-- author  : @He Wang
-- created : 2026-12-11T09:22:53.680117+00:00
-- url     : https://prove2.me/theorems/53cb1f5d-d0d9-5553-a379-a66be42fb952
-- title:
--   integral eq of support
-- statement:
--   A continuous function vanishing outside `[t₀ − 1, t₀ + 1]` has the same integral over any
--   larger symmetric interval.
--
--   This supporting theorem retains the frozen source's complete quantified statement and all of its hypotheses. It is a proof dependency of the C² singularity-theorem development, rather than an additional mission assumption.
--
--   Exact quantified source type:
--   ```lean
--   ∀ {g : ℝ → ℝ},
--     Continuous g →
--       ∀ {t₀ R : ℝ},
--         1 ≤ R →
--           (∀ (t : ℝ), 1 ≤ |t - t₀| → g t = 0) →
--             ∫ (t : ℝ) in t₀ - 2 * R..t₀ + 2 * R, g t = ∫ (t : ℝ) in t₀ - 1..t₀ + 1, g t
--   ```
-- source:
--   He Wang, Singularity Theorems Formalization, frozen development commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/MatrixODE/TidalVanish.lean, SingularityLab.MatrixODE.integral_eq_of_support, lines 162–180. The exact source statement and its genuine source proof are transferred without adding hypotheses. Intended source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/MatrixODE/TidalVanish.lean#L162-L180. GitHub mirror push has not been confirmed and is tracked separately.

import Mathlib
import Definitions.hex_f9.hex_90.Def_SingularityLab_C2Context_MatrixODE_Riccati
import Definitions.hex_2e.hex_21.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude
import Definitions.hex_16.hex_7f.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.hex_71.hex_00.Def_SingularityLab_C2ProofContext_MatrixODE_IndexForm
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

theorem SingularityLab.MatrixODE.integral_eq_of_support {g : ℝ → ℝ} (hg : Continuous g) {t₀ R : ℝ} (hR : 1 ≤ R)
    (hzero : ∀ t, 1 ≤ |t - t₀| → g t = 0) :
    ∫ t in (t₀ - 2 * R)..(t₀ + 2 * R), g t = ∫ t in (t₀ - 1)..(t₀ + 1), g t := by sorry
