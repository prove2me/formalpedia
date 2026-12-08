-- Prove2me | Theorems.hex_d2.hex_60.Thm_StreamDQI_theorem_A_2
-- name    : StreamDQI.theorem_A_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:39:17.385624+00:00
-- url     : https://prove2.me/theorems/d260550f-1f9a-53e2-b6fa-6edf055bd9b3
-- title:
--   Theorem A.2 (p. 36): exponential quantum streaming space advantage for Hermite OPI with ℓ = ⌊q^{1/C}⌋
-- statement:
--   For every $\varepsilon\in(0,1/4)$ there is an integer $C=\Theta_\varepsilon(1)$ such that for every prime $q\ge\Omega_\varepsilon(1)$, streaming Hermite OPI with $\ell=\lfloor q^{1/C}\rfloor$ and $N=(q-1)q^\ell$ satisfies:
--   1. there is a one-pass quantum $(1-\varepsilon)$-approximation with $O((\log N)^{C+1})$ space, $(\log N)^{O(C)}$ preprocessing-update time and $\exp(O((\log N)^{C+1}))$ postprocessing time;
--   2. there is a one-pass quantum $(\alpha_\star-\varepsilon)$-approximation with $O((\log N)^{C+1})$ space and $(\log N)^{O(C)}$ preprocessing-update-postprocessing time;
--   3. for every integer $p\ge1$, every randomized $p$-pass classical $(3/4+\varepsilon)$-approximation has space at least $N^{2\varepsilon/(1+4\varepsilon)}/p$.
--
--   All three items hold with the same $C$ and $q_0$; the constants $K_0$ (in $O(\cdot)$) and $c_0$ (in $(\log N)^{O(C)}$) are absolute; logs are base 2.
--
--   **Formalization Note** The streaming models are those of `StreamDQI.Streaming`: quantum algorithms are `QStreamAlg` (qubits initialised to $|0\dots0\rangle$, arbitrary one- and two-qubit gates, measurements and resets; each entry is written into an input register and a fixed update circuit is applied; space = number of qubits, time = number of gates); classical upper-bound algorithms are `CStreamAlg` (randomized straight-line bit-RAM programs with indirect addressing; space = number of bits, time = instructions plus pointer lengths); classical lower bounds quantify over every distribution on deterministic $p$-pass machines with $2^s$ states (`DetStreamAlg`). Solving means: on every instance and every stream order, the output is an $\alpha$-approximate maximizer with probability at least $0.99$ (`QSolves`, `CSolves`).
--
--   Differences from the source:
--   - generalization: item 3: every randomized p-pass classical (3/4+ε)-approximation (solving every instance with probability ≥ 0.99) → every algorithm with success probability ≥ 2/3 on S ∼ µ in one fixed grouped order; reason: Section 1.1: all lower bounds hold for uniformly random instances in a fixed grouped order; solving implies the hypothesis
--   - encoding: an integer C = Θ_ε(1) → an integer C ≥ 1 chosen after ε (depending only on ε); reason: "Θ_ε(1)" says only that C depends on ε alone; C ≥ 1 makes q^{1/C} meaningful
--   - encoding: O((log N)^{C+1}), (log N)^{O(C)}, exp(O((log N)^{C+1})) → K₀(log₂N)^{C+1}, (log₂N)^{c₀C}, exp(K₀(log₂N)^{C+1}) with absolute K₀, c₀ fixed before ε; reason: O hides absolute constants (Section 1.1)
--   - encoding: a one-pass quantum streaming algorithm with O(·) space and poly/q^{O(·)} time (the paper fixes only the accounting: peak (qu)bits; preprocessing, per-entry update and postprocessing time; arbitrary one- and two-qubit gates) → QStreamAlg: qubits (classical bits are qubits) starting in |0…0⟩, gates from arbitrary one- and two-qubit unitaries, measurements and resets; each entry is written into an input register and one fixed update circuit follows; space = number of qubits, time = number of instructions (the update also pays the input-register width); O(·)/poly bounds as explicit constants C·(…) and c·(qℓ)^c; reason: a concrete model with exactly the paper's accounting; any such algorithm is a quantum streaming algorithm with the same space and time, so the Lean existence claim implies the printed one
--   - generalization: every randomized p-pass classical streaming algorithm using s bits of space → every probability distribution (PMF) over deterministic p-pass machines with 2^s states and arbitrary transition functions of (pass, position, entry, state) and arbitrary output maps; reason: every randomized algorithm with s bits of memory is such a distribution (fix its random choices in advance); the Lean class also allows free randomness and unlimited time, so the lower bound is at least as strong as printed
-- source:
--   arXiv:2610.01902v2, Theorem A.2, p. 36

import Mathlib
import Definitions.hex_e7.hex_ce.Def_StreamDQI_Streaming

set_option autoImplicit false

namespace StreamDQI

/-- **Theorem A.2** (arXiv:2610.01902v2, p. 36). For every `ε ∈ (0, 1/4)` there is an integer
`C = Θ_ε(1)` such that, for every prime `q ≥ Ω_ε(1)`, the following holds for streaming Hermite OPI
with `ℓ = ⌊q^{1/C}⌋` and `N = (q − 1) q^ℓ`:
1. a one-pass quantum `(1 − ε)`-approximation with `O((log N)^{C+1})` space, `(log N)^{O(C)}`
   preprocessing-update time and `exp(O((log N)^{C+1}))` postprocessing time;
2. a one-pass quantum `(α⋆ − ε)`-approximation with `O((log N)^{C+1})` space and `(log N)^{O(C)}`
   preprocessing-update-postprocessing time;
3. for every integer `p ≥ 1`, every randomized `p`-pass classical `(3/4 + ε)`-approximation has
   space at least `N^{2ε/(1+4ε)}/p`.
The `O(·)` constants `K₀, c₀` are absolute; `C` and `q₀` depend only on `ε`. Item 3 already holds
for success probability `2/3` on uniformly random instances in one fixed grouped order
(Section 1.1). -/
theorem theorem_A_2 : ∃ K₀ c₀ : ℝ, 0 < K₀ ∧ 0 < c₀ ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 4 →
    ∃ C : ℕ, 1 ≤ C ∧ ∃ q₀ : ℕ, ∀ (q : ℕ) [Fact q.Prime], q₀ ≤ q →
      (∃ A : QStreamAlg q ⌊(q : ℝ) ^ ((1 : ℝ) / C)⌋₊, QSolves (1 - ε) A ∧
        (A.space : ℝ) ≤ K₀ * Real.logb 2 (((q : ℝ) - 1) * (q : ℝ) ^ ⌊(q : ℝ) ^ ((1 : ℝ) / C)⌋₊) ^ (C + 1) ∧
        (A.preTime : ℝ) ≤ Real.logb 2 (((q : ℝ) - 1) * (q : ℝ) ^ ⌊(q : ℝ) ^ ((1 : ℝ) / C)⌋₊) ^ (c₀ * C) ∧
        (A.updTime : ℝ) ≤ Real.logb 2 (((q : ℝ) - 1) * (q : ℝ) ^ ⌊(q : ℝ) ^ ((1 : ℝ) / C)⌋₊) ^ (c₀ * C) ∧
        (A.postTime : ℝ) ≤ Real.exp (K₀ *
          Real.logb 2 (((q : ℝ) - 1) * (q : ℝ) ^ ⌊(q : ℝ) ^ ((1 : ℝ) / C)⌋₊) ^ (C + 1))) ∧
      (∃ A : QStreamAlg q ⌊(q : ℝ) ^ ((1 : ℝ) / C)⌋₊, QSolves (alphaStar - ε) A ∧
        (A.space : ℝ) ≤ K₀ * Real.logb 2 (((q : ℝ) - 1) * (q : ℝ) ^ ⌊(q : ℝ) ^ ((1 : ℝ) / C)⌋₊) ^ (C + 1) ∧
        (A.preTime : ℝ) ≤ Real.logb 2 (((q : ℝ) - 1) * (q : ℝ) ^ ⌊(q : ℝ) ^ ((1 : ℝ) / C)⌋₊) ^ (c₀ * C) ∧
        (A.updTime : ℝ) ≤ Real.logb 2 (((q : ℝ) - 1) * (q : ℝ) ^ ⌊(q : ℝ) ^ ((1 : ℝ) / C)⌋₊) ^ (c₀ * C) ∧
        (A.postTime : ℝ) ≤ Real.logb 2 (((q : ℝ) - 1) * (q : ℝ) ^ ⌊(q : ℝ) ^ ((1 : ℝ) / C)⌋₊) ^ (c₀ * C)) ∧
      (∀ p s : ℕ, 1 ≤ p → ∀ σ : StreamOrder q ⌊(q : ℝ) ^ ((1 : ℝ) / C)⌋₊, IsGroupedOrder σ →
        ∀ A : PMF (DetStreamAlg q ⌊(q : ℝ) ^ ((1 : ℝ) / C)⌋₊ p (2 ^ s)),
          2 / 3 ≤ classicalMuSuccess (3 / 4 + ε) A σ →
            (((q : ℝ) - 1) * (q : ℝ) ^ ⌊(q : ℝ) ^ ((1 : ℝ) / C)⌋₊) ^ (2 * ε / (1 + 4 * ε)) / p ≤ s) := by sorry

end StreamDQI
