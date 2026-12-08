-- Prove2me | Theorems.hex_57.hex_b3.Thm_OptLindbladSim_theorem_1_2
-- name    : OptLindbladSim.theorem_1_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:48:14.546174+00:00
-- url     : https://prove2.me/theorems/57b3b4ff-b1e4-5c1b-9e95-16df817ff3e3
-- title:
--   Theorem 1.2 — query-optimal simulation: ‖Ẽ − e^{tL}‖_⋄ ≤ ε with O(τ + log(1/ε)/log(e + log(1/ε)/τ)) queries and O[(…)(a + ℓ_ε[log(m+1) + ℓ_ε])] gates
-- statement:
--   There is a universal constant $C>0$ such that for all $s,a_H,a_B\ge0$, $m\ge1$, $\alpha_H,\alpha_B>0$, $t\ge0$ and $0<\varepsilon\le1/2$ there is one query algorithm, fixed by these parameters, with the following properties. Let $\tau=(\alpha_H+\alpha_B^2)t$, $a=a_H+a_B$, $\ell_\varepsilon=\log(e(1+\tau)/\varepsilon)$, $Q(\tau,\varepsilon)=\tau+\log(1/\varepsilon)/\log(e+\log(1/\varepsilon)/\tau)$ for $\tau>0$ and $Q(0,\varepsilon)=0$.
--   - It makes at most $C\,Q(\tau,\varepsilon)$ queries to $U_H$, $U_B$ (forward, inverse or controlled).
--   - It uses at most $C\,Q(\tau,\varepsilon)\bigl(a+\ell_\varepsilon[\log(m+1)+\ell_\varepsilon]\bigr)$ one- and two-qubit gates besides the queries.
--   - For every $H$ and $L_1,\dots,L_m$ on $s$ qubits and every oracle pair with $U_H$ a Hermitian $\alpha_H$-block encoding of $H$ (4) and $U_B$ a projected unitary encoding of $B/\alpha_B$ (5), the channel $\widetilde{\mathcal E}$ it implements (work qubits start in $|0\rangle$ and are traced out) satisfies $\|\widetilde{\mathcal E}-e^{t\mathcal L}\|_\diamond\le\varepsilon$.
--
--   Differences from the source:
--   - reading: O(·) in (7), (8) and "there is a quantum algorithm" → one universal constant C > 0 chosen before every parameter, and one circuit meeting the error, query and gate bounds together; reason: decision D1 and the brief's lean_reading; the proof gives explicit constants (60q queries, (141)-(146))
--   - reading: τ + log(1/ε)/log(e + log(1/ε)/τ) at τ = 0 (undefined) → Qbound 0 ε = 0, so at t = 0 (T = 0) the circuit has no queries and no gates; reason: decision D2: the limit as τ → 0⁺; the identity channel is within ε (pp. 31-33); Lean's x/0 = 0 would have given log(1/ε) instead
--   - reading: queries = applications of Ω = U_H ⊕ U_B ⊕ U_B†, Ω† or controlled versions → calls to U_H and U_B (forward, inverse, optionally controlled), counted by queryCount; reason: p. 4: "one may count calls to U_H, U_B, U_B† separately, which changes the query complexity by at most a constant factor"; the factor 3 is absorbed in C
--   - reading: "a quantum algorithm implementing a channel Ẽ" → a published OracleCircuit (arbitrary one- and two-qubit gates, oracle calls) on the s system wires and work wires that start in |0⟩ and are traced out (circuitChannel), fixed before H, L and the oracles; reason: p. 30: Ẽ(ρ) = Tr_aux[U ι_in ρ ι_in† U†]; the algorithm depends only on the parameters (decision D6); gates are counted by elementaryCount (pitfall 5: no finite gate set)
--   - encoding: H_S, A_H, A_B, E and (4)-(5) → s system qubits; U_H on a_H + s qubits (ancilla first), U_B on a_B + ⌈log₂(m+1)⌉ + s qubits (A_B, the label register E with labels in binary, system); (4)-(5) on these registers (IsQubitHermEnc, IsQubitJumpEnc); a = a_H + a_B; reason: decision D5: Definition 1.1 is about s-qubit operators; P_L keeps the labels 1, …, m, other label strings lie outside H_E
--   - reading: "a qubits in total" → a = a_H + a_B with the split (a_H, a_B) a parameter of the algorithm; reason: the algorithm must know which wires each oracle acts on; the bound depends only on a
--   - encoding: ‖·‖_⋄ (diamond norm) → the published RandomDimReduction.Channel.diamond, an [0,∞]-valued supremum over a reference of the input dimension, compared with ENNReal.ofReal of the bound; reason: for linear maps it equals the usual (unhalved) diamond norm; no junk value
--   - encoding: e^{tL} → the published evolution H L t (matrix exponential of t·generator on matrix units); reason: the exponential of the superoperator L of (2)
-- source:
--   Chen, Gao, Wang, Zhou, Query-Optimal and Gate-Efficient Lindbladian Simulation, arXiv:2609.18757v2, Theorem 1.2, p. 4

import Definitions.hex_f7.hex_b5.Def_OptLindbladSim_QueryModel

set_option autoImplicit false
set_option synthInstance.maxSize 4096
open scoped Matrix ComplexConjugate ComplexOrder

namespace OptLindbladSim

open LindbladQueryOptimal.Simulation

/-- Theorem 1.2 (Query-optimal simulation), arXiv:2609.18757v2, p. 4: there is a universal constant
`C` such that for all `s, a_H, a_B ≥ 0`, `m ≥ 1`, `α_H, α_B > 0`, `t ≥ 0` and `0 < ε ≤ 1/2` there is one
query algorithm (a circuit of one- and two-qubit gates and calls to `U_H`, `U_B`, fixed by these
parameters) that makes at most `C·Q(τ, ε)` queries, uses at most
`C·Q(τ, ε)(a + ℓ_ε[log(m+1) + ℓ_ε])` one- and two-qubit gates besides the queries
(`τ = (α_H + α_B²)t`, `a = a_H + a_B`, `ℓ_ε = log(e(1+τ)/ε)`,
`Q(τ, ε) = τ + log(1/ε)/log(e + log(1/ε)/τ)`, `Q(0, ε) = 0`), and whose channel `Ẽ` (ancillas
in `|0⟩`, traced out) satisfies `‖Ẽ − e^{tL}‖_⋄ ≤ ε` for every `H` and `L_1, …, L_m` on `s` qubits and
every oracle pair satisfying (4)-(5). -/
theorem theorem_1_2 :
    ∃ C : ℝ, 0 < C ∧
      ∀ (s aH aB m : ℕ) (αH αB t ε : ℝ), 1 ≤ m → 0 < αH → 0 < αB → 0 ≤ t → 0 < ε → ε ≤ 1 / 2 →
        ∃ c : OracleCircuit s 2 (oWidth s aH aB m),
          (queryCount c : ℝ) ≤ C * Qbound (alphaTot αH αB * t) ε ∧
          (elementaryCount c.gates : ℝ) ≤
            C * gateExpr (alphaTot αH αB * t) ε (aH + aB) m (ellEps (alphaTot αH αB * t) ε) ∧
          ∀ (H : Op (Bits s)) (L : Fin m → Op (Bits s)) (UH : Op (Bits (aH + s)))
            (UB : Op (Bits (aB + labQubits m + s))),
            IsQubitHermEnc s aH αH UH H → IsQubitJumpEnc s aB m αB UB L →
            RandomDimReduction.Channel.diamond
                (fun X => circuitChannel c (oracles UH UB) X - evolution H L t X) ≤
              ENNReal.ofReal ε := by sorry

end OptLindbladSim
