-- Prove2me | Theorems.hex_4b.hex_0e.Thm_SingularityLab_Scalar_classical_focusing
-- name    : SingularityLab.Scalar.classical_focusing
-- status  : Proved
-- author  : @He Wang
-- created : 2026-12-10T17:43:27.145005+00:00
-- url     : https://prove2.me/theorems/4b0eb8f7-6da0-5e4b-8189-2517b1ccda4d
-- title:
--   Classical scalar focusing from initial contraction
-- statement:
--   Let $W:\mathbb R\to\mathbb R$ have genuine first and second derivatives $W'$ and $W''$, with $W''$ continuous. Suppose $\kappa>0$, $W(0)=1$, $W'(0)=-\kappa$, and $W''(t)\le0$ wherever $t\in[0,1/\kappa]$ and $W(t)>0$. Then
--   $$\exists t\in(0,1/\kappa]\quad W(t)=0.$$
--   This is the zero-budget case of finite-interval scalar focusing. No global causal, Einstein equation, or geodesic-incompleteness conclusion is part of the statement.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen development commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Scalar/ClassicalLimit.lean, SingularityLab.Scalar.classical_focusing, lines 48–55. Publication snapshot 71bfd054da07a745863f0e1afdb08415dc7d9966; verified original source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Scalar/ClassicalLimit.lean#L48-L55. The exact Lean statement and proof are supplied to Prove2Me.
--
--   Published software citation: He Wang, Singularity Theorems Formalization, version 0.1.0. GitHub v0.1.0: https://github.com/iphysresearch/singularity-theorems-formalization/tree/v0.1.0 . Versioned declaration source: https://github.com/iphysresearch/singularity-theorems-formalization/blob/v0.1.0/SingularityLab/Scalar/ClassicalLimit.lean#L48-L55 . Zenodo DOI: https://doi.org/10.5281/zenodo.25089525 . ORCID: 0000-0002-1353-391X. License: Apache-2.0 for source code and documentation; CC BY 4.0 only for separately enumerated author-owned PDF appendices (none included in this software release).

import Mathlib


/-!
# SG-01 §2.1: classical limit `a = 0`

With `a = 0` the budget lemma reduces to the standard one-dimensional focusing statement:
initial contraction `W 0 = 1`, `W' 0 = -κ < 0` and pointwise concavity `W'' ≤ 0` (wherever
`W > 0`) force a zero of `W` in `(0, 1/κ]`.

Scope.  The budget criterion relaxes only the *pointwise concavity* hypothesis of this scalar
comparison problem: `W'' ≤ a W` with `a ≥ 0` replaces `W'' ≤ 0`, at the price of the finite-interval
budget `∫₀ᵀ a < κ`, `1 ≤ (κ - ∫₀ᵀ a) T`, which couples `a` to the prescribed initial contraction `κ`
and to the interval length `T`.  Nothing here weakens any other hypothesis of the
Hawking–Penrose theorem (chronology, generic condition, trapped set, global causal structure).
-/

namespace SingularityLab.Scalar

open Set intervalIntegral

variable {W W' W'' : ℝ → ℝ} {T κ : ℝ}









end SingularityLab.Scalar

open Set Filter Topology MeasureTheory intervalIntegral
variable {W W' W'' : ℝ → ℝ} {T κ : ℝ}

theorem SingularityLab.Scalar.classical_focusing
    (hW : ∀ t, HasDerivAt W (W' t) t) (hW' : ∀ t, HasDerivAt W' (W'' t) t)
    (hW''c : Continuous W'')
    (hκ : 0 < κ) (hW0 : W 0 = 1) (hW'0 : W' 0 = -κ)
    (hconc : ∀ t ∈ Icc 0 κ⁻¹, 0 < W t → W'' t ≤ 0) :
    ∃ t ∈ Ioc 0 κ⁻¹, W t = 0 := by sorry
