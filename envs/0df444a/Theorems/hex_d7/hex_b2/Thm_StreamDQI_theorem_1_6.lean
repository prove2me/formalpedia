-- Prove2me | Theorems.hex_d7.hex_b2.Thm_StreamDQI_theorem_1_6
-- name    : StreamDQI.theorem_1_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:38:47.830601+00:00
-- url     : https://prove2.me/theorems/d7b2f88d-c95d-588b-9d82-1a3c572dce45
-- title:
--   Theorem 1.6 (p. 5): doubly efficient one-pass quantum streaming for every α < 1
-- statement:
--   Let $\alpha\in(0,1)$ and an integer $\ell\ge1$. For every prime $q\ge\Omega_\alpha(\ell\log(\ell+1))$ there is a one-pass quantum streaming algorithm solving $(\alpha,q,\ell)$-HOPI with $O(q\ell\log q)$ space, $\mathrm{poly}(q,\ell)$ preprocessing-update time and $q^{O(q\ell)}$ postprocessing time: absolute $C$ and $c$, and $C_\alpha$ depending on $\alpha$, with space $\le Cq\ell\log_2q$, preprocessing and update times $\le c(q\ell)^c$ and postprocessing time $\le q^{Cq\ell}$ whenever $q\ge C_\alpha\ell\log_2(\ell+1)$.
--
--   **Formalization Note** The streaming models are those of `StreamDQI.Streaming`: quantum algorithms are `QStreamAlg` (qubits initialised to $|0\dots0\rangle$, arbitrary one- and two-qubit gates, measurements and resets; each entry is written into an input register and a fixed update circuit is applied; space = number of qubits, time = number of gates); classical upper-bound algorithms are `CStreamAlg` (randomized straight-line bit-RAM programs with indirect addressing; space = number of bits, time = instructions plus pointer lengths); classical lower bounds quantify over every distribution on deterministic $p$-pass machines with $2^s$ states (`DetStreamAlg`). Solving means: on every instance and every stream order, the output is an $\alpha$-approximate maximizer with probability at least $0.99$ (`QSolves`, `CSolves`).
--
--   Differences from the source:
--   - encoding: a one-pass quantum streaming algorithm with O(·) space and poly/q^{O(·)} time (the paper fixes only the accounting: peak (qu)bits; preprocessing, per-entry update and postprocessing time; arbitrary one- and two-qubit gates) → QStreamAlg: qubits (classical bits are qubits) starting in |0…0⟩, gates from arbitrary one- and two-qubit unitaries, measurements and resets; each entry is written into an input register and one fixed update circuit follows; space = number of qubits, time = number of instructions (the update also pays the input-register width); O(·)/poly bounds as explicit constants C·(…) and c·(qℓ)^c; reason: a concrete model with exactly the paper's accounting; any such algorithm is a quantum streaming algorithm with the same space and time, so the Lean existence claim implies the printed one
-- source:
--   arXiv:2610.01902v2, Theorem 1.6, p. 5

import Mathlib
import Definitions.hex_e7.hex_ce.Def_StreamDQI_Streaming

set_option autoImplicit false

namespace StreamDQI

/-- **Theorem 1.6** (arXiv:2610.01902v2, p. 5). Let `α ∈ (0, 1)` and an integer `ℓ ≥ 1` be
arbitrary. For every prime `q ≥ Ω_α(ℓ log(ℓ + 1))`, there is a one-pass quantum streaming
algorithm solving `(α, q, ℓ)`-HOPI with `O(q ℓ log q)` space, `poly(q, ℓ)` preprocessing-update
time and `q^{O(qℓ)}` postprocessing time. `C` and the polynomial `c (qℓ)^c` are absolute; `C_α`
depends only on `α`. -/
theorem theorem_1_6 : ∃ C : ℝ, 0 < C ∧ ∃ c : ℕ, ∀ α : ℝ, 0 < α → α < 1 →
    ∃ Cα : ℝ, 0 < Cα ∧ ∀ (ℓ q : ℕ) [Fact q.Prime], 1 ≤ ℓ →
      Cα * ((ℓ : ℝ) * Real.logb 2 ((ℓ : ℝ) + 1)) ≤ q →
      ∃ A : QStreamAlg q ℓ, QSolves α A ∧
        (A.space : ℝ) ≤ C * q * ℓ * Real.logb 2 q ∧
        (A.preTime : ℝ) ≤ c * ((q : ℝ) * ℓ) ^ c ∧
        (A.updTime : ℝ) ≤ c * ((q : ℝ) * ℓ) ^ c ∧
        (A.postTime : ℝ) ≤ (q : ℝ) ^ (C * q * ℓ) := by sorry

end StreamDQI
