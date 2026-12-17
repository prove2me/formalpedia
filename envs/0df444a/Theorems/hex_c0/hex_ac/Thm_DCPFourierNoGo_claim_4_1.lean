-- Prove2me | Theorems.hex_c0.hex_ac.Thm_DCPFourierNoGo_claim_4_1
-- name    : DCPFourierNoGo.claim_4_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:20:55.56328+00:00
-- url     : https://prove2.me/theorems/c0acbc83-f179-5919-b52c-52209fe1e8d8
-- title:
--   Claim 4.1 — dephasing one control qubit costs at most $\sqrt{K/N}$
-- statement:
--   Throughout, $n\ge1$ and $N=2^n$. Let $H_1,\dots,H_m:\mathbb Z_N\to[K]$ be arbitrary digest functions and let $\rho_d$ be the input state of Theorem 2.1. Let $\rho_{d,i}$ be $\rho_d$ with the control qubit $b_i$ dephased. For every coordinate $i\in[m]$ and every $d\in\{0,1\}$,
--
--   $$
--   \|\rho_d-\rho_{d,i}\|_1\le\sqrt{\frac KN}.
--   $$
--
--   Summed over the $m$ coordinates in a hybrid argument, this bound gives Theorem 2.1.
--
--   Differences from the source:
--   - generalization: d ∈ {0,1} (Section 4's notation for the least-significant bit of d) → every secret d ∈ Z_N, sign (−1)^{d h} computed from d's representative in [0, N); reason: the state depends only on d mod 2; d = 0, 1 is the paper's case
--   - generalization: samples indexed by i ∈ [m] → samples indexed by an arbitrary finite type ι, m = |ι|; reason: ι = Fin m is the paper's case
--   - encoding: [K] = {1,…,K} → Fin K = {0,…,K−1}; reason: relabelling of a finite set; no instance changes
--   - encoding: (−1)^{d(f⁰_y(b) − f⁰_y(b′))} → (−1)^{d f⁰_y(b)} · (−1)^{d f⁰_y(b′)}; reason: equal for all integers since (−1)^{−k} = (−1)^k
-- source:
--   Gupte, Ragavan, Zhandry, A Fourier-Label Information-Loss Barrier for Dihedral Coset Algorithms, arXiv:2609.40062v1, Claim 4.1, p. 8

import Mathlib
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_8e.hex_b8.Def_DCPFourierNoGo_RegevState

namespace DCPFourierNoGo

/-- **Claim 4.1** (arXiv:2609.40062v1, p. 8). Let `n ≥ 1`, `N = 2^n`, let the `m` samples be
indexed by a finite set `ι`, and let `H_j : Z_N → [K]` (`j ∈ ι`) be arbitrary digest functions.
For every coordinate `i` and every secret `d`, dephasing the control qubit `b_i` of the input
state `ρ_d` of Theorem 2.1 moves it by at most `√(K/N)` in trace norm:
`‖ρ_d − ρ_{d,i}‖₁ ≤ √(K/N)`. -/
theorem claim_4_1 {ι : Type} [Fintype ι] [DecidableEq ι] (n K : ℕ) (hn : 1 ≤ n)
    (H : ι → ZMod (2 ^ n) → Fin K) (i : ι) (d : ZMod (2 ^ n)) :
    WildeQIT.traceNorm (rho H d - rhoDephOne H d i) ≤ Real.sqrt ((K : ℝ) / 2 ^ n) := by sorry

end DCPFourierNoGo
