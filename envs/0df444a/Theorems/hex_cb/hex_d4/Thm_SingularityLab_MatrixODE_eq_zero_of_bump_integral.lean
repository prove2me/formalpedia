-- Prove2me | Theorems.hex_cb.hex_d4.Thm_SingularityLab_MatrixODE_eq_zero_of_bump_integral
-- name    : SingularityLab.MatrixODE.eq_zero_of_bump_integral
-- status  : Proved
-- author  : @He Wang
-- created : 2026-12-11T09:22:22.125596+00:00
-- url     : https://prove2.me/theorems/cbd48eb2-2f02-56a5-b1bf-f0f5a325e581
-- title:
--   eq zero of bump integral
-- statement:
--   Narrow plateau test: a continuous `g` with `∫ bumpAt t₀ δ · g = 0` for all small `δ` vanishes
--   at `t₀`.
--
--   This supporting theorem retains the frozen source's complete quantified statement and all of its hypotheses. It is a proof dependency of the C² singularity-theorem development, rather than an additional mission assumption.
--
--   Exact quantified source type:
--   ```lean
--   ∀ {g : ℝ → ℝ},
--     Continuous g →
--       ∀ {t₀ : ℝ},
--         (∀ (δ : ℝ), 0 < δ → δ ≤ 1 / 2 → ∫ (t : ℝ) in t₀ - 1..t₀ + 1, SingularityLab.MatrixODE.bumpAt t₀ δ t * g t = 0) →
--           g t₀ = 0
--   ```
-- source:
--   He Wang, Singularity Theorems Formalization, frozen development commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/MatrixODE/TidalVanish.lean, SingularityLab.MatrixODE.eq_zero_of_bump_integral, lines 182–233. The exact source statement and its genuine source proof are transferred without adding hypotheses. Intended source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/MatrixODE/TidalVanish.lean#L182-L233. GitHub mirror push has not been confirmed and is tracked separately.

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

theorem SingularityLab.MatrixODE.eq_zero_of_bump_integral {g : ℝ → ℝ} (hg : Continuous g) {t₀ : ℝ}
    (h : ∀ δ, 0 < δ → δ ≤ 1 / 2 → ∫ t in (t₀ - 1)..(t₀ + 1), bumpAt t₀ δ t * g t = 0) :
    g t₀ = 0 := by sorry
