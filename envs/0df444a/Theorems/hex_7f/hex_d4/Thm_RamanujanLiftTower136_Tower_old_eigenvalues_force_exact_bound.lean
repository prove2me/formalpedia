-- Prove2me | Theorems.hex_7f.hex_d4.Thm_RamanujanLiftTower136_Tower_old_eigenvalues_force_exact_bound
-- name    : RamanujanLiftTower136.Tower.old_eigenvalues_force_exact_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:03:19.196525+00:00
-- url     : https://prove2.me/theorems/7fd4aca9-c414-5edc-b29b-f0f853f6dfeb
-- title:
--   §8.2: persistent eigenvalues + $\lambda^*(G_n)\le2\sqrt p+\varepsilon_n$, $\varepsilon_n\to0$ force the exact bound
-- statement:
--   This is the argument of Section 8.2 ("Old eigenvalues never disappear"): in a tower in which nontrivial eigenvalues persist, an asymptotic Ramanujan bound already forces the exact bound at every level.
--
--   **Setting.** Let $\lambda_n=\lambda^*(G_n)$ be the largest absolute nontrivial eigenvalue at level $n$. Because the pullback $J_n$ carries mean-zero eigenvectors at level $n$ to mean-zero eigenvectors at level $n+1$ with the same eigenvalue, the sequence $(\lambda_n)$ is nondecreasing. Suppose a full-spectrum estimate
--   $$\lambda_n\le c+\varepsilon_n\qquad(n\ge0)$$
--   holds with $c=2\sqrt p$.
--
--   **Statement.**
--
--   1. **An excess persists.** If $\lambda_m\ge c+\delta$ at some level $m$, then $\varepsilon_n\ge\delta$ for every $n\ge m$.
--
--   2. **Exactness is forced.** If $\varepsilon_n\to0$, then $\lambda_n\le c$ for every $n$.
--
--   As the source notes, this uses only monotonicity. It does not apply to unrelated graph sequences, to a fixed positive error, or to bounds on only the newly introduced eigenvalues.
--
--   **Formalization Note** The eigenvalue sequence is abstracted as a monotone real sequence; its monotonicity is the persistence property of Section 8.2.
-- source:
--   Strongly explicit Ramanujan 2-lift towers via Hilbert modular forms (mission paper), Section 8.2 'Old eigenvalues never disappear': 'In any fixed-degree tower with this property, full-spectrum estimates of the form λ*(G_n) ≤ 2√p + ε_n, ε_n → 0, would already force every level to obey the exact bound: an excess δ > 0 at one level would imply ε_n ≥ δ at all later levels.'

import Mathlib

theorem RamanujanLiftTower136.Tower.old_eigenvalues_force_exact_bound :
    ∀ (lam eps : ℕ → ℝ) (c : ℝ), Monotone lam → (∀ n, lam n ≤ c + eps n) →
      (∀ (δ : ℝ) (m : ℕ), c + δ ≤ lam m → ∀ n, m ≤ n → δ ≤ eps n) ∧
      (Filter.Tendsto eps Filter.atTop (nhds 0) → ∀ n, lam n ≤ c) := by sorry
