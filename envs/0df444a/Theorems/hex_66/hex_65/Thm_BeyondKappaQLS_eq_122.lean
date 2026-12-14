-- Prove2me | Theorems.hex_66.hex_65.Thm_BeyondKappaQLS_eq_122
-- name    : BeyondKappaQLS.eq_122
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:28:57.126904+00:00
-- url     : https://prove2.me/theorems/6665f435-7244-5a9f-aac8-08d241116b13
-- title:
--   Eq. (122) (error bound for Dirichlet filtering of $G_0[0;1]$)
-- statement:
--   Let $A$ be invertible with $\|A\|\le1$, block encoded by $O_A$, $|b\rangle$ a normalized state prepared by $O_b$, $x=A^{-1}|b\rangle$, $\beta>0$. Let $G_0,G_1$ be as in Corollary 9, $\Pi_0=G_0G_0^\dagger$, $\Pi_1=G_1G_1^\dagger$, $W=(2\Pi_0-I)(I-2\Pi_1)$, and $d=2m+1$ a positive odd integer. Then
--   $$\Big\|D_d(W)G_0\begin{bmatrix}0\\1\end{bmatrix}-\frac{\beta}{\|x\|^2+\beta^2}G_0\begin{bmatrix}x\\\beta\end{bmatrix}\Big\|\le\frac{\sqrt{\beta^2+1}}{\|x\|^2+\beta^2}\,\frac{\|A^{-1\dagger}x\|}{d}.$$
--
--   Differences from the source:
--   - encoding: positive odd integer d → d = 2m + 1, m : ℕ; reason: the same
--   - reading: A block encoded by O_A (Eq. (20), A = G_1† O_A G_0) → standard form A = (⟨0|⊗I) O_A (|0⟩⊗I), O_A unitary on ℂ^{nA} ⊗ ℂ^N for every ancilla size nA ≥ 1; reason: the paper's first simplified form (p. 12), used by its solvers (Eq. (100)); any block encoding with query-free isometries G_0, G_1 becomes one of this form at the same query cost
--   - encoding: an invertible square matrix A, vectors |b⟩, x → A : Matrix (Fin N) (Fin N) ℂ, vectors Fin N → ℂ, every N; reason: the paper's finite-dimensional setting; same objects
-- source:
--   Dalzell, Li and Su, arXiv:2607.07691v2, Eq. (122), p. 36

import Mathlib
import Definitions.hex_9f.hex_32.Def_BeyondKappaQLS_Query
import Definitions.hex_d6.hex_18.Def_BeyondKappaQLS_Augmented
import Definitions.hex_57.hex_96.Def_BeyondKappaQLS_Dirichlet

set_option autoImplicit false

open Matrix

namespace BeyondKappaQLS

/-- **Eq. (122)** (filtering error bound, arXiv:2607.07691v2, Section 4.4, p. 36). Let `A` be
invertible with `‖A‖ ≤ 1`, block encoded by `O_A`, `|b⟩` a normalized state prepared by `O_b`,
`x = A⁻¹|b⟩`, `β > 0`, `G₀`, `G₁` as in Corollary 9, `Π₀ = G₀G₀†`, `Π₁ = G₁G₁†`,
`W = (2Π₀ − I)(I − 2Π₁)` and `d = 2m + 1`. Then
`‖D_d(W)G₀[0;1] − (β/(‖x‖²+β²)) G₀[x;β]‖ ≤ (√(β²+1)/(‖x‖²+β²)) ‖A^{-1†}x‖/d`. -/
theorem eq_122 {N nA : ℕ} [NeZero N] [NeZero nA] (A : Matrix (Fin N) (Fin N) ℂ)
    (b : Fin N → ℂ) (OA : Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ)
    (Ob : Matrix (Fin N) (Fin N) ℂ) (hinst : IsQLSInstance A b OA Ob) (β : ℝ) (hβ : 0 < β)
    (m : ℕ) :
    vnorm (dirichletOp m (walkOp (augPi0 N nA) (augPi1 β OA Ob)) *ᵥ (augG0 N nA *ᵥ augVec 0 1) -
        ((β / (vnorm (solution A b) ^ 2 + β ^ 2) : ℝ) : ℂ) •
          (augG0 N nA *ᵥ augVec (solution A b) β)) ≤
      Real.sqrt (β ^ 2 + 1) / (vnorm (solution A b) ^ 2 + β ^ 2) *
        vnorm ((A⁻¹)ᴴ *ᵥ solution A b) / (2 * m + 1) := by sorry

end BeyondKappaQLS
