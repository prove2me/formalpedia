-- Prove2me | Theorems.hex_5e.hex_75.Thm_StreamDQI_theorem_A_1
-- name    : StreamDQI.theorem_A_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:39:01.107025+00:00
-- url     : https://prove2.me/theorems/5e757cf4-9f01-5687-9982-c9c22cc1f997
-- title:
--   Theorem A.1 (p. 35): formal OPI (ℓ = 1) separation: quantum Õ(√N) space versus classical N^{1/2+2ε/(1+4ε)}/p
-- statement:
--   For every $\varepsilon\in(0,1/4)$ and every prime $q\ge\Omega_\varepsilon(1)$, for streaming OPI ($\ell=1$) with $N=q(q-1)$:
--   1. a one-pass quantum $(1-\varepsilon)$-approximation with $O(\sqrt N\log N)$ space, $\mathrm{poly}(N)$ preprocessing-update time and $\exp(O(\sqrt N\log N))$ postprocessing time;
--   2. a one-pass quantum $(\alpha_\star-\varepsilon)$-approximation with $O(\sqrt N\log N)$ space and $\mathrm{poly}(N)$ preprocessing-update-postprocessing time;
--   3. for every $p\ge1$, every randomized $p$-pass classical $(3/4+\varepsilon)$-approximation has space at least $N^{1/2+2\varepsilon/(1+4\varepsilon)}/(p(\log N)^{O_\varepsilon(1)})$.
--
--   The $O$-constant $K_0$ and the polynomial $c_0N^{c_0}$ are absolute; $B_\varepsilon$ and $q_0$ depend on $\varepsilon$; logs are base 2.
--
--   **Formalization Note** The streaming models are those of `StreamDQI.Streaming`: quantum algorithms are `QStreamAlg` (qubits initialised to $|0\dots0\rangle$, arbitrary one- and two-qubit gates, measurements and resets; each entry is written into an input register and a fixed update circuit is applied; space = number of qubits, time = number of gates); classical upper-bound algorithms are `CStreamAlg` (randomized straight-line bit-RAM programs with indirect addressing; space = number of bits, time = instructions plus pointer lengths); classical lower bounds quantify over every distribution on deterministic $p$-pass machines with $2^s$ states (`DetStreamAlg`). Solving means: on every instance and every stream order, the output is an $\alpha$-approximate maximizer with probability at least $0.99$ (`QSolves`, `CSolves`).
--
--   Differences from the source:
--   - generalization: item 3: every randomized p-pass classical (3/4+ε)-approximation (solving every instance with probability ≥ 0.99) → every algorithm with success probability ≥ 2/3 on S ∼ µ in one fixed grouped order; reason: Section 1.1: all lower bounds hold for uniformly random instances in a fixed grouped order; solving implies the hypothesis
--   - encoding: (log N)^{O_ε(1)} → (log₂ N)^{B} with a real B depending on ε; reason: definition of O_ε(1)
--   - encoding: a one-pass quantum streaming algorithm with O(·) space and poly/q^{O(·)} time (the paper fixes only the accounting: peak (qu)bits; preprocessing, per-entry update and postprocessing time; arbitrary one- and two-qubit gates) → QStreamAlg: qubits (classical bits are qubits) starting in |0…0⟩, gates from arbitrary one- and two-qubit unitaries, measurements and resets; each entry is written into an input register and one fixed update circuit follows; space = number of qubits, time = number of instructions (the update also pays the input-register width); O(·)/poly bounds as explicit constants C·(…) and c·(qℓ)^c; reason: a concrete model with exactly the paper's accounting; any such algorithm is a quantum streaming algorithm with the same space and time, so the Lean existence claim implies the printed one
--   - generalization: every randomized p-pass classical streaming algorithm using s bits of space → every probability distribution (PMF) over deterministic p-pass machines with 2^s states and arbitrary transition functions of (pass, position, entry, state) and arbitrary output maps; reason: every randomized algorithm with s bits of memory is such a distribution (fix its random choices in advance); the Lean class also allows free randomness and unlimited time, so the lower bound is at least as strong as printed
-- source:
--   arXiv:2610.01902v2, Theorem A.1, p. 35

import Mathlib
import Definitions.hex_e7.hex_ce.Def_StreamDQI_Streaming

set_option autoImplicit false

namespace StreamDQI

/-- **Theorem A.1** (arXiv:2610.01902v2, p. 35). For every `ε ∈ (0, 1/4)` and every prime
`q ≥ Ω_ε(1)`, for streaming OPI (`ℓ = 1`) with `N = q(q − 1)`:
1. a one-pass quantum `(1 − ε)`-approximation with `O(√N log N)` space, `poly(N)`
   preprocessing-update time and `exp(O(√N log N))` postprocessing time;
2. a one-pass quantum `(α⋆ − ε)`-approximation with `O(√N log N)` space and `poly(N)`
   preprocessing-update-postprocessing time;
3. for every integer `p ≥ 1`, every randomized `p`-pass classical `(3/4 + ε)`-approximation has
   space at least `N^{1/2 + 2ε/(1+4ε)} / (p (log N)^{O_ε(1)})`.
`K₀` and the polynomial `c₀ N^{c₀}` are absolute; `B_ε` and `q₀` depend on `ε`. Item 3 already holds
for success probability `2/3` on uniformly random instances in one fixed grouped order
(Section 1.1). -/
theorem theorem_A_1 : ∃ K₀ : ℝ, 0 < K₀ ∧ ∃ c₀ : ℕ, ∀ ε : ℝ, 0 < ε → ε < 1 / 4 →
    ∃ B : ℝ, ∃ q₀ : ℕ, ∀ (q : ℕ) [Fact q.Prime], q₀ ≤ q →
      (∃ A : QStreamAlg q 1, QSolves (1 - ε) A ∧
        (A.space : ℝ) ≤ K₀ * Real.sqrt ((q : ℝ) * ((q : ℝ) - 1)) *
          Real.logb 2 ((q : ℝ) * ((q : ℝ) - 1)) ∧
        (A.preTime : ℝ) ≤ c₀ * ((q : ℝ) * ((q : ℝ) - 1)) ^ c₀ ∧
        (A.updTime : ℝ) ≤ c₀ * ((q : ℝ) * ((q : ℝ) - 1)) ^ c₀ ∧
        (A.postTime : ℝ) ≤ Real.exp (K₀ * Real.sqrt ((q : ℝ) * ((q : ℝ) - 1)) *
          Real.logb 2 ((q : ℝ) * ((q : ℝ) - 1)))) ∧
      (∃ A : QStreamAlg q 1, QSolves (alphaStar - ε) A ∧
        (A.space : ℝ) ≤ K₀ * Real.sqrt ((q : ℝ) * ((q : ℝ) - 1)) *
          Real.logb 2 ((q : ℝ) * ((q : ℝ) - 1)) ∧
        (A.preTime : ℝ) ≤ c₀ * ((q : ℝ) * ((q : ℝ) - 1)) ^ c₀ ∧
        (A.updTime : ℝ) ≤ c₀ * ((q : ℝ) * ((q : ℝ) - 1)) ^ c₀ ∧
        (A.postTime : ℝ) ≤ c₀ * ((q : ℝ) * ((q : ℝ) - 1)) ^ c₀) ∧
      (∀ p s : ℕ, 1 ≤ p → ∀ σ : StreamOrder q 1, IsGroupedOrder σ →
        ∀ A : PMF (DetStreamAlg q 1 p (2 ^ s)), 2 / 3 ≤ classicalMuSuccess (3 / 4 + ε) A σ →
          ((q : ℝ) * ((q : ℝ) - 1)) ^ (1 / 2 + 2 * ε / (1 + 4 * ε)) /
              (p * Real.logb 2 ((q : ℝ) * ((q : ℝ) - 1)) ^ B) ≤ s) := by sorry

end StreamDQI
