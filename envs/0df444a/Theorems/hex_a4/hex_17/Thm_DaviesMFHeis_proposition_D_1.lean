-- Prove2me | Theorems.hex_a4.hex_17.Thm_DaviesMFHeis_proposition_D_1
-- name    : DaviesMFHeis.proposition_D_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:15:43.740908+00:00
-- url     : https://prove2.me/theorems/a4170979-961b-554e-8480-fe02d13d9d66
-- title:
--   Proposition D.1 — Cheeger lower bound $\mathrm{gap}(L)\ge\Phi_*^2/(2\|L\|_{\infty,\infty})$ for reversible birth–death chains
-- statement:
--   **Proposition D.1 (Cheeger lower bound for 1D chains).** Let $L$ be the generator of a reversible birth-and-death chain on $\{0,\dots,N\}$, $N\ge1$, with stationary distribution $\pi>0$, written in the paper's transposed convention: $L_{i,j}$ is the rate from $j$ to $i$, so $L_{i,j}\ge0$ for $i\ne j$, $\sum_iL_{i,j}=0$, $L_{i,j}=0$ for $|i-j|>1$, and $\pi_jL_{i,j}=\pi_iL_{j,i}$. Then
--
--   $$\mathrm{gap}(L)\ \ge\ \frac{\Phi_*^2}{2\|L\|_{\infty,\infty}},\qquad \|L\|_{\infty,\infty}=\max_i\sum_j|L_{i,j}|,\qquad \Phi_*=\min_{0<m\le N}\frac{\pi(m-1)L_{m,m-1}}{\min\{\pi([0,m-1]),\pi([m,N])\}},$$
--
--   where $\mathrm{gap}(L)$ is the smallest nonzero eigenvalue of $-L$.
--
--   Differences from the source:
--   - reading: L_{m,m−1} in (D.2) for 'the generator L of a birth-and-death chain' → the transposed convention L_{i,j} = rate(j → i), columns summing to 0; reason: the paper's convention for its generators (footnote 8, p. 14); with it π(m−1)L_{m,m−1} is the equilibrium flow across the cut between m−1 and m
--   - encoding: chain on {0, …, N} → N ≥ 1; reason: for N = 0 the minimum defining Φ* is over an empty set
--   - encoding: gap = smallest nonzero eigenvalue of −L → EReal infimum of −Re μ over the nonzero complex eigenvalues μ of L; reason: a reversible generator has real spectrum
-- source:
--   Basso, Bergamaschi, Lin, Ragone, Stubbs, Spectral Gap of the Davies Generator for the Mean-Field Heisenberg Model, arXiv:2607.21798v1, Proposition D.1, p. 37

import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model

open Matrix MFHeisGibbs Set

namespace DaviesMFHeis

/-- **Proposition D.1** (p. 37). Let `L` be the generator of a reversible birth-and-death chain on
`{0, …, N}` (`N ≥ 1`) with stationary distribution `π > 0`, in the paper's transposed convention
(`L_{i,j}` is the rate from `j` to `i`; off-diagonal entries `≥ 0`, columns sum to `0`,
`L_{i,j} = 0` for `|i − j| > 1`, `π_j L_{i,j} = π_i L_{j,i}`). Then
`gap(L) ≥ Φ*² / (2‖L‖_{∞,∞})`, `‖L‖_{∞,∞} = max_i ∑_j |L_{i,j}|`,
`Φ* = min_{0<m≤N} π(m−1) L_{m,m−1} / min{π([0,m−1]), π([m,N])}`. -/
theorem proposition_D_1 (N : ℕ) (hN : 1 ≤ N) (p : Fin (N + 1) → ℝ) (hp : ∀ i, 0 < p i)
    (hp1 : ∑ i, p i = 1) (L : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (hoff : ∀ i j, i ≠ j → 0 ≤ L i j) (hcol : ∀ j, ∑ i, L i j = 0)
    (hbd : ∀ i j : Fin (N + 1), 1 < |(i : ℤ) - (j : ℤ)| → L i j = 0)
    (hrev : ∀ i j, p j * L i j = p i * L j i) :
    let mass : ℕ → ℕ → ℝ := fun a b =>
      ∑ i : Fin (N + 1), if a ≤ (i : ℕ) ∧ (i : ℕ) ≤ b then p i else 0
    let Φ : ℝ := ⨅ m : Fin N,
      p m.castSucc * L m.succ m.castSucc / min (mass 0 m) (mass (m + 1) N)
    let normL : ℝ := ⨆ i, ∑ j, |L i j|
    ((Φ ^ 2 / (2 * normL) : ℝ) : EReal) ≤ matGap (L.map (fun r : ℝ => (r : ℂ))) := by sorry

end DaviesMFHeis
