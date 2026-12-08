-- Prove2me | Theorems.hex_bd.hex_fe.Thm_StreamDQI_theorem_1_5
-- name    : StreamDQI.theorem_1_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:38:09.521544+00:00
-- url     : https://prove2.me/theorems/bdfedb37-453b-5740-9e44-41f4535ba42f
-- title:
--   Theorem 1.5 (p. 5): triply efficient one-pass quantum streaming for every α < α⋆
-- statement:
--   Let $\alpha\in(0,\alpha_\star)$. For every prime $q\ge\Omega_\alpha(1)$ and every integer $\ell\ge1$ there is a one-pass quantum streaming algorithm solving $(\alpha,q,\ell)$-HOPI with $O(q\ell\log q)$ space and $\mathrm{poly}(q,\ell)$ preprocessing-update-postprocessing time: there are an absolute $C$ and a fixed polynomial bound $c(q\ell)^c$, and for each $\alpha$ a threshold $q_0$, such that for every prime $q\ge q_0$ and $\ell\ge1$ the algorithm has at most $Cq\ell\log_2q$ qubits and preprocessing, update and postprocessing times at most $c(q\ell)^c$.
--
--   **Formalization Note** The streaming models are those of `StreamDQI.Streaming`: quantum algorithms are `QStreamAlg` (qubits initialised to $|0\dots0\rangle$, arbitrary one- and two-qubit gates, measurements and resets; each entry is written into an input register and a fixed update circuit is applied; space = number of qubits, time = number of gates); classical upper-bound algorithms are `CStreamAlg` (randomized straight-line bit-RAM programs with indirect addressing; space = number of bits, time = instructions plus pointer lengths); classical lower bounds quantify over every distribution on deterministic $p$-pass machines with $2^s$ states (`DetStreamAlg`). Solving means: on every instance and every stream order, the output is an $\alpha$-approximate maximizer with probability at least $0.99$ (`QSolves`, `CSolves`).
--
--   Differences from the source:
--   - encoding: a one-pass quantum streaming algorithm with O(·) space and poly/q^{O(·)} time (the paper fixes only the accounting: peak (qu)bits; preprocessing, per-entry update and postprocessing time; arbitrary one- and two-qubit gates) → QStreamAlg: qubits (classical bits are qubits) starting in |0…0⟩, gates from arbitrary one- and two-qubit unitaries, measurements and resets; each entry is written into an input register and one fixed update circuit follows; space = number of qubits, time = number of instructions (the update also pays the input-register width); O(·)/poly bounds as explicit constants C·(…) and c·(qℓ)^c; reason: a concrete model with exactly the paper's accounting; any such algorithm is a quantum streaming algorithm with the same space and time, so the Lean existence claim implies the printed one
-- source:
--   arXiv:2610.01902v2, Theorem 1.5, p. 5

import Mathlib
import Definitions.hex_e7.hex_ce.Def_StreamDQI_Streaming

set_option autoImplicit false

namespace StreamDQI

/-- **Theorem 1.5** (arXiv:2610.01902v2, p. 5). Let `α ∈ (0, α⋆)`. For every prime `q ≥ Ω_α(1)`
and every integer `ℓ ≥ 1`, there is a one-pass quantum streaming algorithm solving
`(α, q, ℓ)`-HOPI with `O(q ℓ log q)` space and `poly(q, ℓ)` preprocessing-update-postprocessing
time. The constant `C` of `O(·)` and the polynomial `c (qℓ)^c` are absolute (Section 1.1); the
threshold `q₀` depends on `α`. -/
theorem theorem_1_5 : ∃ C : ℝ, 0 < C ∧ ∃ c : ℕ, ∀ α : ℝ, 0 < α → α < alphaStar →
    ∃ q₀ : ℕ, ∀ (q ℓ : ℕ) [Fact q.Prime], q₀ ≤ q → 1 ≤ ℓ →
      ∃ A : QStreamAlg q ℓ, QSolves α A ∧
        (A.space : ℝ) ≤ C * q * ℓ * Real.logb 2 q ∧
        (A.preTime : ℝ) ≤ c * ((q : ℝ) * ℓ) ^ c ∧
        (A.updTime : ℝ) ≤ c * ((q : ℝ) * ℓ) ^ c ∧
        (A.postTime : ℝ) ≤ c * ((q : ℝ) * ℓ) ^ c := by sorry

end StreamDQI
