-- Prove2me | Theorems.hex_91.hex_2c.Thm_BipartiteQS_TwoQubit_theorem_2_35
-- name    : BipartiteQS.TwoQubit.theorem_2_35
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T14:23:43.355004+00:00
-- url     : https://prove2.me/theorems/912cc286-f989-5347-9456-845bb92eee32
-- title:
--   Theorem 2.35 (Bravyi) — the two-qubit spectral inequalities (2.83)–(2.86) are necessary and sufficient for spectrum $r$ and local spectra $(a,1-a)$, $(b,1-b)$
-- statement:
--   Let $\rho_{AB}$ be a density operator on $\mathbb C^2\otimes\mathbb C^2$ with spectrum $r_1\ge r_2\ge r_3\ge r_4$ and local spectra $(a,1-a)$ of $\rho_A$ and $(b,1-b)$ of $\rho_B$, where $a,b\le\frac12$. Then
--   $$a\ge r_3+r_4\ (2.83),\qquad b\ge r_3+r_4\ (2.84),\qquad a+b\ge r_2+r_3+2r_4\ (2.85),\qquad |a-b|\le\min\{r_1-r_3,r_2-r_4\}\ (2.86).$$
--   Conversely, if $r_1\ge r_2\ge r_3\ge r_4\ge0$ with $\sum_ir_i=1$ and $a,b\le\frac12$ satisfy (2.83)–(2.86), there is a density operator of two qubits with spectrum $(r_1,r_2,r_3,r_4)$ and local spectra $(a,1-a)$ and $(b,1-b)$.
--
--   Differences from the source:
--   - reading: converse "if these inequalities hold" (for the spectrum (r₁, …, r₄)) → r is nonincreasing, nonnegative and sums to 1; reason: the standing assumption of the theorem is that r is the spectrum of a density operator; without nonnegativity the converse fails, e.g. r = (0.7, 0.3, 0.1, −0.1), a = b = 1/2 satisfies (2.83)–(2.86) but no density operator has eigenvalue −0.1
--   - encoding: "ρ has spectrum r", "local spectra (a, 1 − a), (b, 1 − b)" → charpoly ρ = ∏ᵢ (X − rᵢ) with r antitone, charpoly ρ_A = (X − a)(X − (1 − a)), charpoly ρ_B = (X − b)(X − (1 − b)); reason: for Hermitian matrices the characteristic polynomial lists the eigenvalues with multiplicity, so these are the same conditions
--   - encoding: indices r₁, …, r₄ → r 0, …, r 3; reason: Lean's 0-based Fin 4
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, Theorem 2.35, p. 79

import Mathlib
import Definitions.hex_92.hex_cc.Def_BipartiteQS_TwoQubit_States

set_option autoImplicit false

namespace BipartiteQS.TwoQubit

/-- **Theorem 2.35** (Bravyi; p. 79). Let `ρ_{AB}` be a two-qubit density operator with spectrum
`r₁ ≥ r₂ ≥ r₃ ≥ r₄` and local spectra `(a, 1 − a)` of `ρ_A` and `(b, 1 − b)` of `ρ_B`, with
`a, b ≤ 1/2`. Then (indices `0`-based in Lean)
`a ≥ r₃ + r₄` (2.83), `b ≥ r₃ + r₄` (2.84), `a + b ≥ r₂ + r₃ + 2r₄` (2.85) and
`|a − b| ≤ min{r₁ − r₃, r₂ − r₄}` (2.86).
Conversely, if `r₁ ≥ … ≥ r₄ ≥ 0` with `∑ rᵢ = 1` and `a, b ≤ 1/2` satisfy these inequalities,
there is a two-qubit density operator with spectrum `r` and local spectra `(a, 1 − a)` and
`(b, 1 − b)`. -/
theorem theorem_2_35 :
    (∀ (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (r : Fin 4 → ℝ) (a b : ℝ),
      IsDensity ρ → Antitone r → HasSpectrum ρ r →
      HasSpectrum (traceB ρ) ![a, 1 - a] → HasSpectrum (traceA ρ) ![b, 1 - b] →
      a ≤ 1 / 2 → b ≤ 1 / 2 →
      r 2 + r 3 ≤ a ∧ r 2 + r 3 ≤ b ∧ r 1 + r 2 + 2 * r 3 ≤ a + b ∧
        |a - b| ≤ min (r 0 - r 2) (r 1 - r 3)) ∧
    (∀ (r : Fin 4 → ℝ) (a b : ℝ),
      Antitone r → (∀ i, 0 ≤ r i) → ∑ i, r i = 1 → a ≤ 1 / 2 → b ≤ 1 / 2 →
      r 2 + r 3 ≤ a → r 2 + r 3 ≤ b → r 1 + r 2 + 2 * r 3 ≤ a + b →
      |a - b| ≤ min (r 0 - r 2) (r 1 - r 3) →
      ∃ ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, IsDensity ρ ∧ HasSpectrum ρ r ∧
        HasSpectrum (traceB ρ) ![a, 1 - a] ∧ HasSpectrum (traceA ρ) ![b, 1 - b]) := by sorry

end BipartiteQS.TwoQubit
