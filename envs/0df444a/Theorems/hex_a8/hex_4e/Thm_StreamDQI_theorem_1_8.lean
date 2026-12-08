-- Prove2me | Theorems.hex_a8.hex_4e.Thm_StreamDQI_theorem_1_8
-- name    : StreamDQI.theorem_1_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:39:00.23307+00:00
-- url     : https://prove2.me/theorems/a84e1f58-3207-500c-a1f6-135b60e9bb5b
-- title:
--   Theorem 1.8 (p. 5): near-matching one-pass classical algorithm with O_{ℓ,α}(q^{1+ℓκ(α)} log q) space
-- statement:
--   Let $\alpha\in(3/4,1)$, $\ell\ge1$ and a prime $q\ge3$. There is a randomized one-pass classical streaming algorithm solving $(\alpha,q,\ell)$-HOPI with $O_{\ell,\alpha}(q^{1+\ell\kappa(\alpha)}\log q)$ space, $\mathrm{poly}(q,\ell)$ preprocessing-update time and $q^{O(q\ell)}$ postprocessing time: absolute $c$ and $C_0$, and for each $\alpha,\ell$ a constant $C$, with space $\le Cq^{1+\ell\kappa(\alpha)}\log_2q$, preprocessing and update times $\le c(q\ell)^c$ and postprocessing time $\le q^{C_0q\ell}$.
--
--   **Formalization Note** The streaming models are those of `StreamDQI.Streaming`: quantum algorithms are `QStreamAlg` (qubits initialised to $|0\dots0\rangle$, arbitrary one- and two-qubit gates, measurements and resets; each entry is written into an input register and a fixed update circuit is applied; space = number of qubits, time = number of gates); classical upper-bound algorithms are `CStreamAlg` (randomized straight-line bit-RAM programs with indirect addressing; space = number of bits, time = instructions plus pointer lengths); classical lower bounds quantify over every distribution on deterministic $p$-pass machines with $2^s$ states (`DetStreamAlg`). Solving means: on every instance and every stream order, the output is an $\alpha$-approximate maximizer with probability at least $0.99$ (`QSolves`, `CSolves`).
--
--   Differences from the source:
--   - encoding: a randomized one-pass classical streaming algorithm (model not fixed beyond the space and time accounting) → CStreamAlg: a randomized straight-line bit-RAM (arbitrary three-bit Boolean instructions and fair coins, direct and indirect addressing charged by pointer length), each entry written into an input field; space = number of bits; preprocessing, update and postprocessing time = instruction costs; O(·)/poly bounds as explicit constants; reason: a concrete model with the paper's accounting; any such program is a randomized streaming algorithm with the same space and time, so the Lean existence claim implies the printed one
-- source:
--   arXiv:2610.01902v2, Theorem 1.8, p. 5

import Mathlib
import Definitions.hex_e7.hex_ce.Def_StreamDQI_Streaming

set_option autoImplicit false

namespace StreamDQI

/-- **Theorem 1.8** (arXiv:2610.01902v2, p. 5). Let `α ∈ (3/4, 1)`, an integer `ℓ ≥ 1` and a prime
`q ≥ 3` be arbitrary. There is a randomized one-pass classical streaming algorithm solving
`(α, q, ℓ)`-HOPI with `O_{ℓ,α}(q^{1+ℓκ(α)} log q)` space, `poly(q, ℓ)` preprocessing-update time
and `q^{O(qℓ)}` postprocessing time. The polynomial `c (qℓ)^c` and the constant `C₀` of
`q^{O(qℓ)}` are absolute; the space constant `C` depends on `ℓ` and `α`. Algorithms are
straight-line randomized bit-RAM programs (`CStreamAlg`). -/
theorem theorem_1_8 : ∃ c : ℕ, ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ α : ℝ, 3 / 4 < α → α < 1 →
    ∀ ℓ : ℕ, 1 ≤ ℓ → ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [Fact q.Prime], 3 ≤ q →
      ∃ A : CStreamAlg q ℓ, CSolves α A ∧
        (A.space : ℝ) ≤ C * (q : ℝ) ^ (1 + (ℓ : ℝ) * kappa α) * Real.logb 2 q ∧
        (A.preTime : ℝ) ≤ c * ((q : ℝ) * ℓ) ^ c ∧
        (A.updTime : ℝ) ≤ c * ((q : ℝ) * ℓ) ^ c ∧
        (A.postTime : ℝ) ≤ (q : ℝ) ^ (C₀ * q * ℓ) := by sorry

end StreamDQI
