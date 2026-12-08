-- Prove2me | Theorems.hex_4a.hex_29.Thm_OptLindbladSim_theorem_9_1
-- name    : OptLindbladSim.theorem_9_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:49:56.800509+00:00
-- url     : https://prove2.me/theorems/4a299425-ba81-5fb7-b867-bfa37def4ddd
-- title:
--   Theorem 9.1 — gate complexity of time-dependent simulation: O(τ + …) queries and O[(τ + …)(a + ℓ_ε[log(m+1) + ℓ_ε])] gates, ℓ_ε = log(e(1 + τ + L_L T²)/ε)
-- statement:
--   Under the assumptions of Theorem 8.1: there is a universal constant $C>0$ such that for all $s,a_H,a_B\ge0$, $m\ge1$, $\alpha_H,\alpha_B>0$, $T\ge0$, $L_L\ge0$ and $0<\varepsilon\le1/2$ there are a grid size $J\ge1$, a time register of $k$ qubits with $J\le2^k$ and one query algorithm, fixed by these parameters, that makes at most $C\,Q(\tau,\varepsilon)$ queries, uses at most $C\,Q(\tau,\varepsilon)\bigl(a+\ell_\varepsilon[\log(m+1)+\ell_\varepsilon]\bigr)$ one- and two-qubit gates besides the queries, $\ell_\varepsilon=\log(e(1+\tau+L_LT^2)/\varepsilon)$, $a=a_H+a_B$, and whose channel satisfies $\|\widetilde{\mathcal E}-\mathcal E(T,0)\|_\diamond\le\varepsilon$ for all data satisfying (96) and every time-indexed oracle pair satisfying (97)-(98) on its grid.
--
--   Differences from the source:
--   - reading: O(·) in (7), (8) and "there is a quantum algorithm" → one universal constant C > 0 chosen before every parameter, and one circuit meeting the error, query and gate bounds together; reason: decision D1 and the brief's lean_reading; the proof gives explicit constants (60q queries, (141)-(146))
--   - reading: τ + log(1/ε)/log(e + log(1/ε)/τ) at τ = 0 (undefined) → Qbound 0 ε = 0, so at t = 0 (T = 0) the circuit has no queries and no gates; reason: decision D2: the limit as τ → 0⁺; the identity channel is within ε (pp. 31-33); Lean's x/0 = 0 would have given log(1/ε) instead
--   - reading: queries = applications of Ω = U_H ⊕ U_B ⊕ U_B†, Ω† or controlled versions → calls to U_H and U_B (forward, inverse, optionally controlled), counted by queryCount; reason: p. 4: "one may count calls to U_H, U_B, U_B† separately, which changes the query complexity by at most a constant factor"; the factor 3 is absorbed in C
--   - reading: "a quantum algorithm implementing a channel Ẽ" → a published OracleCircuit (arbitrary one- and two-qubit gates, oracle calls) on the s system wires and work wires that start in |0⟩ and are traced out (circuitChannel), fixed before H, L and the oracles; reason: p. 30: Ẽ(ρ) = Tr_aux[U ι_in ρ ι_in† U†]; the algorithm depends only on the parameters (decision D6); gates are counted by elementaryCount (pitfall 5: no finite gate set)
--   - encoding: H_S, A_H, A_B, E and (4)-(5) → s system qubits; U_H on a_H + s qubits (ancilla first), U_B on a_B + ⌈log₂(m+1)⌉ + s qubits (A_B, the label register E with labels in binary, system); (4)-(5) on these registers (IsQubitHermEnc, IsQubitJumpEnc); a = a_H + a_B; reason: decision D5: Definition 1.1 is about s-qubit operators; P_L keeps the labels 1, …, m, other label strings lie outside H_E
--   - reading: "the coherent time-indexed oracle model (97)-(98)", "available for the discretization size J selected by the algorithm" → the algorithm chooses J ≥ 1 and a k-qubit time register with J ≤ 2^k; each oracle is Σ_j |j⟩⟨j|_T ⊗ U_j (timeOracle); the block at j < J satisfies (98) at t_j = jT/J; blocks at unused indices j ≥ J are arbitrary Hermitian unitaries (resp. unitaries); reason: decision D7 and pitfall 10: J is chosen by the algorithm, before the data; the proof uses grid size nJ, not always a power of two (p. 46), so the register may be larger than J; unspecified blocks cannot be relied on
--   - encoding: (96) for H(s), B(s), s ∈ [0, T] → IsTDData: on [0, T], H(s) Hermitian, ‖H(s)‖ ≤ α_H, ‖B(s)‖ ≤ α_B, ‖L_s − L_r‖_⋄ ≤ L_L|s − r|; reason: the paper's standing assumptions of Section 8 (p. 32)
--   - encoding: E(T, 0) = T exp(∫_0^T L_s ds) → propagator H L T: the value at T of the solution of ∂_t E = L_t E, E(0) = Id on [0, T], applied with propApply; reason: decision D8; under (96) the solution exists and is unique, so the value chosen is E(T, 0)
--   - encoding: ‖·‖_⋄ (diamond norm) → the published RandomDimReduction.Channel.diamond, an [0,∞]-valued supremum over a reference of the input dimension, compared with ENNReal.ofReal of the bound; reason: for linear maps it equals the usual (unhalved) diamond norm; no junk value
-- source:
--   Chen, Gao, Wang, Zhou, Query-Optimal and Gate-Efficient Lindbladian Simulation, arXiv:2609.18757v2, Theorem 9.1, p. 35

import Definitions.hex_f7.hex_b5.Def_OptLindbladSim_QueryModel

set_option autoImplicit false
set_option synthInstance.maxSize 4096
open scoped Matrix ComplexConjugate ComplexOrder

namespace OptLindbladSim

open LindbladQueryOptimal.Simulation

/-- Theorem 9.1 (Gate complexity), arXiv:2609.18757v2, p. 35: under the assumptions of
Theorem 8.1, there is a universal constant `C` such that for all parameters and `0 < ε ≤ 1/2` one
query algorithm on a grid of its choice approximates `E(T, 0)` within diamond-norm error `ε`, with
at most `C·Q(τ, ε)` queries and at most `C·Q(τ, ε)(a + ℓ_ε[log(m+1) + ℓ_ε])` one- and two-qubit
gates besides the queries, `ℓ_ε = log(e(1 + τ + L_L T²)/ε)`, `a = a_H + a_B`. -/
theorem theorem_9_1 :
    ∃ C : ℝ, 0 < C ∧
      ∀ (s aH aB m : ℕ) (αH αB T LL ε : ℝ), 1 ≤ m → 0 < αH → 0 < αB → 0 ≤ T → 0 ≤ LL →
        0 < ε → ε ≤ 1 / 2 →
        ∃ (k J : ℕ) (c : OracleCircuit s 2 (oWidthT k s aH aB m)), 1 ≤ J ∧ J ≤ 2 ^ k ∧
          (queryCount c : ℝ) ≤ C * Qbound (alphaTot αH αB * T) ε ∧
          (elementaryCount c.gates : ℝ) ≤
            C * gateExpr (alphaTot αH αB * T) ε (aH + aB) m
              (ellEps (alphaTot αH αB * T + LL * T ^ 2) ε) ∧
          ∀ (H : ℝ → Op (Bits s)) (L : ℝ → Fin m → Op (Bits s))
            (UH : Bits k → Op (Bits (aH + s))) (UB : Bits k → Op (Bits (aB + labQubits m + s))),
            IsTDData H L αH αB LL T → IsTimeIndexedOracle J T αH αB H L UH UB →
            RandomDimReduction.Channel.diamond
                (fun X => circuitChannel c (tdOracles UH UB) X - propApply H L T X) ≤
              ENNReal.ofReal ε := by sorry

end OptLindbladSim
