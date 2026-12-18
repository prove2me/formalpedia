-- Prove2me | Theorems.hex_79.hex_06.Thm_GateEffTDHS_proposition_2
-- name    : GateEffTDHS.proposition_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:02:04.508695+00:00
-- url     : https://prove2.me/theorems/7906478a-798d-5bc1-9148-6f630ff3c8e1
-- title:
--   Proposition 2 — auxiliary-space lower bound: J ≥ βT²/(16ε) and Ω(a + log(1 + βT²/ε)) auxiliary qubits
-- statement:
--   Let $a\ge1$, $\alpha>0$, $\beta\ge0$ and $0<\varepsilon\le\min\{1/2,\alpha T/8\}$, and let $J=2^m$. Consider any algorithm that is given only the HAM-T_J oracle (3) with $t_j=jT/J$ for an $n$-qubit system (any $n\ge0$), i.e. whose output map is a function of the oracle block family alone, and that approximates $U_H(T)$ to error $\varepsilon$ for every $H$ satisfying (2): for every such $H$, every HAM-T_J block family for $H$ and every unit state $\psi$, its output is within $\varepsilon$ of $|0\rangle_W\otimes U_H(T)\psi$. Then
--   $$J\ge\frac{\beta T^2}{16\varepsilon}.$$
--   Moreover there is an absolute constant $c>0$ (independent of all parameters) such that every such algorithm satisfies
--   $$a+\log_2J\ \ge\ c\Big(a+\log\Big(1+\frac{\beta T^2}{\varepsilon}\Big)\Big),$$
--   where $a+\log_2J$ is the number of qubits of the oracle registers $A$ and $T$ beyond $S$; that is, the algorithm requires $\Omega(a+\log(1+\beta T^2/\varepsilon))$ auxiliary qubits beyond $S$.
--
--   Differences from the source:
--   - generalization: an algorithm that, given only HAM-T_J, approximates U_H(T) to error ε (an output operator A with ‖A − U_H(T)‖ ≤ ε) → any map Alg from the oracle block family to an output map Ket(S) → Ket(W ⊗ S), W an arbitrary finite auxiliary register, with ‖Alg(O)ψ − |0⟩_W ⊗ U_H(T)ψ‖ ≤ ε for every unit ψ; reason: the operator-norm criterion is the instance W one-dimensional with a linear output map, and the full-output criterion of Theorems 9 and 14 is the instance with ancillas; the lower bound over the larger class specializes to the source
--   - reading: approximates U_H(T) for every H satisfying (2), given only HAM-T_J → for every H satisfying (2) and every HAM-T_J block family for H (Hermitian unitary O_j with block H(jT/J)/α, Definition 2); reason: the algorithm sees only the oracle, which Definition 2 fixes only up to its block-encoding property; the proof uses one such family (Pauli X on a qubit of A)
--   - reading: α > 0 (Definition 1) and β a Lipschitz constant, implicit → hypotheses 0 < α and 0 ≤ β; reason: Definition 1 states α > 0; with β < 0 no H satisfies (2) on [0,T], T > 0, and log(1 + βT²/ε) is not the source quantity
--   - encoding: system Hilbert space H_S, a-qubit register A, J a power of two → n-qubit system Bits n for every n ≥ 0, J = 2^m, the published IsHamiltonian, IsHAMT, propagator; reason: a change of coordinates; the source statement is for an arbitrary system and the Lean quantifies over every n
--   - encoding: Ω(a + log(1 + βT²/ε)) auxiliary qubits beyond S → one absolute constant c > 0 chosen before every parameter with c·(a + log(1 + βT²/ε)) ≤ a + m, where a + m = a + log₂ J is the width of the oracle registers A and T (natural logarithm); reason: the absolute-constant reading of Ω and the auxiliary-qubit count of the proof (PDF p. 6); the logarithm base is absorbed in c
-- source:
--   Chen, Gao, Ji, Li, Wang, Zhou, Gate-Efficient Implementation of the Query-Optimal Time-Dependent Hamiltonian Simulation, arXiv:2608.30629v1, Proposition 2, p. 5

import Definitions.hex_8b.hex_27.Def_GateEffTDHS_OracleAlgorithm

open scoped Matrix.Norms.L2Operator

namespace GateEffTDHS

open TDHamSim.QueryOptimal

/-- Proposition 2, p. 5 (auxiliary-space lower bound), both clauses.
(a) For `a ≥ 1` and `0 < ε ≤ min{1/2, αT/8}`, every algorithm whose output depends only on the
HAM-T_J oracle (`J = 2^m`, sample times `t_j = jT/J`) and that approximates `U_H(T)` to error `ε`
for every `H` satisfying (2) has `J ≥ βT²/(16ε)`.
(b) Hence, with one absolute constant `c > 0` chosen before every parameter, the number
`a + log₂ J = a + m` of auxiliary qubits beyond `S` (the oracle's registers `A` and `T`) is at
least `c · (a + log(1 + βT²/ε))`. -/
theorem proposition_2 :
    (∀ (n a m : ℕ) (α β T ε : ℝ) (κ : Type) [Fintype κ] [DecidableEq κ] (z : κ)
        (Alg : OracleAlgorithm n a m κ),
        1 ≤ a → 0 < α → 0 ≤ β → 0 < ε → ε ≤ 1 / 2 → ε ≤ α * T / 8 →
        ApproximatesEvolution z Alg α β T ε →
        β * T ^ 2 / (16 * ε) ≤ (2 ^ m : ℝ)) ∧
    (∃ c : ℝ, 0 < c ∧
      ∀ (n a m : ℕ) (α β T ε : ℝ) (κ : Type) [Fintype κ] [DecidableEq κ] (z : κ)
        (Alg : OracleAlgorithm n a m κ),
        1 ≤ a → 0 < α → 0 ≤ β → 0 < ε → ε ≤ 1 / 2 → ε ≤ α * T / 8 →
        ApproximatesEvolution z Alg α β T ε →
        c * ((a : ℝ) + Real.log (1 + β * T ^ 2 / ε)) ≤ (a : ℝ) + m) := by sorry
