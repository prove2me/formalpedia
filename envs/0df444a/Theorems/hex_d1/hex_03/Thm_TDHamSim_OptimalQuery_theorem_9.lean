-- Prove2me | Theorems.hex_d1.hex_03.Thm_TDHamSim_OptimalQuery_theorem_9
-- name    : TDHamSim.OptimalQuery.theorem_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:03:50.223177+00:00
-- url     : https://prove2.me/theorems/d1035630-b2ef-52a8-965c-a1e72e066ccc
-- title:
--   Theorem 9 — query-optimal time-dependent Hamiltonian simulation: 12q HAM-T queries, Õ(q(a+1)max{q, βT²/ε, (αT)^{3/2}/√ε}) gates, full-state error ε
-- statement:
--   There are universal constants $C>0$ and $k\in\mathbb N$ such that the following holds for every number $n$ of system qubits, every number $a$ of block-encoding qubits, every $\alpha>0$, $\beta\ge0$, $T>0$ and $0<\varepsilon\le1/2$. There exist a power of two $J=2^m$ (the HAM-T grid $t_j=jT/J$), a natural number $q$ with
--   $$q\le C\Bigl(\alpha T+\frac{\log(1/\varepsilon)}{\log(e+\log(1/\varepsilon)/(\alpha T))}\Bigr),$$
--   a number of auxiliary wires (register $W$) and one fixed oracle circuit $U_{\rm sim}$ such that:
--   - its ordinary gates are arbitrary one- and two-qubit unitaries;
--   - it makes exactly $12q$ queries to the controlled HAM-T$_J$ oracle;
--   - it has at most $C\,g\,(\log(2+g+1/\varepsilon))^k$ other gates, where $g=q(a+1)\max\{q,\beta T^2/\varepsilon,(\alpha T)^{3/2}/\sqrt\varepsilon\}$;
--   - for every $H:[0,T]\to\mathrm{Herm}(\mathbb C^{2^n})$ with $\|H(t)\|\le\alpha$ and $\|H(t)-H(s)\|\le\beta|t-s|$ for all $s,t\in[0,T]$, every HAM-T$_J$ oracle of Definition 3 for $H$ (Hermitian unitary blocks $O_j$ with $(\langle0|_A\otimes I)O_j(|0\rangle_A\otimes I)=H(t_j)/\alpha$) and every unit vector $\psi_0$,
--   $$\bigl\|U_{\rm sim}(|0\rangle_W\otimes\psi_0)-|0\rangle_W\otimes U_H(T)\psi_0\bigr\|\le\varepsilon .$$
--
--   The circuit (its wires, gates, grid and $q$) is chosen before $H$ and the oracle; only the oracle matrix depends on $H$. The case $\alpha T\le\varepsilon$ is included (the paper uses the identity circuit, $q=0$).
--
--   Differences from the source:
--   - encoding: n-qubit system S, a-qubit ancilla A, time register T, operator (spectral) norms → bit-string bases Bits n, Bits a, Fin J, finite coordinate matrices Mat and vectors Ket, spectral norm opNorm (the published TDHamSim.QueryOptimal model); reason: a change of coordinates covering every source instance
--   - reading: q = O(αT + log(1/ε)/log(e + log(1/ε)/(αT))) → one universal constant C > 0, chosen before n, a, α, β, T, ε, H and the oracle, with q ≤ C·qStar α T ε; reason: the proof chooses q = ⌈c⋆(αT + L/log(e + L/(αT)))⌉ with "a sufficiently large universal constant c⋆" (p. 26); L = log(12/ε) is within a constant factor of log(1/ε) for ε ≤ 1/2
--   - reading: Õ(q(a+1)max{q, βT²/ε, (αT)^{3/2}/√ε}) one- and two-qubit gates → extraGates c ≤ C·g·(log(2 + g + 1/ε))^k with g = gateScale a α β T ε q and universal C, k; reason: p. 28: "The tilde suppresses polylogarithmic overhead from equality tests, reversible arithmetic, controls on the time-index and reuse registers, and single-qubit rotation synthesis"
--   - reading: "there exist an auxiliary register W and a unitary circuit U_sim … The circuit uses 12q queries … one- and two-qubit gates" → ∃ m q kW and one ConstDepthUnitary.OCircuit on n + kW wires, IsStandard (arbitrary one- and two-qubit gates), queries = 12q to controlledHAMT O (J = 2^m), chosen before ∀ H O; Simulates is the full-state error on all wires; reason: p. 10: J is "a power of two chosen by the algorithm" and "a controlled application of HAM-T counts as one query"; Algorithm 2 (p. 27) builds the circuit from α, β, T, ε, a, n only; the closing remark on a fixed universal gate set (p. 28) is a remark, not part of the theorem
--   - encoding: U_H(T), the time-ordered propagator → the published propagator H T T (the solution of i U' = H U, U(0) = I on [0,T], selected by choice); reason: a Lipschitz H has a unique such solution, so the selected value is U_H(T)
-- source:
--   Chen, Gao, Wang, Zhou, Time-Dependent Hamiltonian Simulation with Optimal Query Complexity, arXiv:2608.06094v1, Theorem 9, p. 26

import Definitions.hex_d9.hex_d0.Def_TDHamSim_QueryOptimal_Resources
import Definitions.hex_84.hex_86.Def_TDHamSim_OptimalQuery_GateBound

open scoped Matrix.Norms.L2Operator

namespace TDHamSim.OptimalQuery

open TDHamSim.QueryOptimal

/-- Theorem 9 (Query and gate complexity), arXiv:2608.06094v1, p. 26: universal constants `C`, `k`
chosen before every parameter; for every `n, a`, `α > 0`, `β ≥ 0`, `T > 0`, `0 < ε ≤ 1/2` there are
a HAM-T grid `J = 2^m`, a natural number `q ≤ C(αT + log(1/ε)/log(e + log(1/ε)/(αT)))`, `kW`
auxiliary wires and one fixed oracle circuit of one- and two-qubit gates with exactly `12q`
controlled-HAM-T queries and at most `C g (log(2 + g + 1/ε))^k` other gates,
`g = q(a+1) max{q, βT²/ε, (αT)^{3/2}/√ε}`, that simulates `U_H(T)` to full-state error `ε` for
every admissible `H` and every HAM-T oracle of Definition 3 at that grid. -/
theorem theorem_9 :
    ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ (n a : ℕ) (α β T ε : ℝ),
      0 < α → 0 ≤ β → 0 < T → 0 < ε → ε ≤ 1 / 2 →
      ∃ m q kW : ℕ, ∃ c : ConstDepthUnitary.OCircuit (Wires n kW) (1 + m + a + n),
        c.IsStandard ∧ c.queries = 12 * q ∧ (q : ℝ) ≤ C * qStar α T ε ∧
        (extraGates c : ℝ) ≤ softO C k (gateScale a α β T ε q) ε ∧
        ∀ (H : ℝ → Mat (Bits n)) (O : Fin (2 ^ m) → Mat (Bits a × Bits n)),
          IsHamiltonian H α β T → IsHAMT H α T O →
          Simulates c (controlledHAMT O) (propagator H T T) ε := by sorry

end TDHamSim.OptimalQuery
