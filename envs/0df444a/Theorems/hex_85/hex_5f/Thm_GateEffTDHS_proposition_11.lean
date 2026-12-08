-- Prove2me | Theorems.hex_85.hex_5f.Thm_GateEffTDHS_proposition_11
-- name    : GateEffTDHS.proposition_11
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:59:48.740957+00:00
-- url     : https://prove2.me/theorems/855f34e6-fce8-545b-8cd1-72e9f9e49cc1
-- title:
--   Proposition 11 — controlled S◦ and controlled (S◦)† with O(a + log J + 1) gates and clean work qubits, every power of two J
-- statement:
--   There is an absolute constant $C>0$ such that for every power of two $J=2^m$ ($m\ge0$, so $J=1$ is included), every number $a$ of block-encoding qubits, every number $n$ of system qubits and every $0<w\le1$ (the §3 setting $w=\alpha T/J$ with $J\ge\alpha T>0$), each of controlled $S^\circ$ and controlled $(S^\circ)^\dagger$, where $S^\circ=R_{J-1}\cdots R_0$ acts on the flag $P$, time register $T$, block-encoding register $A$ and system $S$, has an implementation by a circuit of one- and two-qubit gates with no oracle queries such that
--   $$\#\text{gates}\le C(a+m+1),\qquad \#\text{work qubits}\le C(a+m+1).$$
--   The circuit acts exactly as controlled $S^\circ$ (resp. $(S^\circ)^\dagger$) on every input when its work qubits start in zero, and returns them to zero.
--
--   **Formalization Note** The related Open platform item TDHamSim.QueryOptimal.proposition_10 states the same bounds only for $m\ge1$; the paper's Proposition 11 covers every power of two ($W^\star_1=I$), so this item states all $m\ge0$. Relative to the source it is not a generalization.
--
--   Differences from the source:
--   - encoding: qubit registers Z, P, T, A, S, the update product S◦ = R_{J−1}⋯R_0 on the direct sum S ⊕ TAS → bit-string bases, the published `physical m a n (updates (2^m) a n w)` on 1+m+a+n wires and `ctrl` for the control Z; reason: a change of coordinates covering every source instance
--   - encoding: the §3 setting J ≥ αT > 0 with w = αT/J → every w with 0 < w ≤ 1; reason: S◦ depends on α, T, J only through w, and every w ∈ (0,1] arises as αT/J; same instances
--   - encoding: O(a + log J + 1) one- and two-qubit gates and O(a + log J + 1) auxiliary qubits initialized and returned to zero → one absolute constant C > 0 chosen before m, a, n, w and the choice of S◦ or (S◦)†; a query-free standard circuit with extraGates ≤ C(a+m+1), k ≤ C(a+m+1) work wires, and `Implements` (exact on every input, work wires start and end in zero); reason: absolute-constant reading of O(·); log J = m for J = 2^m
-- source:
--   Chen, Gao, Ji, Li, Wang, Zhou, Gate-Efficient Implementation of the Query-Optimal Time-Dependent Hamiltonian Simulation, arXiv:2608.30629v1, Proposition 11, p. 13

import Definitions.hex_d9.hex_d0.Def_TDHamSim_QueryOptimal_Resources

open scoped Matrix.Norms.L2Operator

namespace GateEffTDHS

open TDHamSim.QueryOptimal

/-- Proposition 11, p. 13 (controlled implementation of `S◦`), for every power of two
`J = 2^m`, `J = 1` included. There is an absolute constant `C > 0` such that for every `m`, every
number `a` of block-encoding qubits, every number `n` of system qubits and every `0 < w ≤ 1`
(§3: `w = αT/J` with `J ≥ αT > 0`), each of controlled `S◦` and controlled `(S◦)†`
(`S◦ = R_{J−1} ⋯ R_0`, published `updates`, on the physical wires: control `Z`, flag `P`, time
register `T`, block-encoding register `A`, system `S`) has a query-free circuit of one- and
two-qubit gates with at most `C(a + m + 1)` gates and `C(a + m + 1)` work qubits; it is exact on
every input when the work qubits start in zero, and returns them to zero. -/
theorem proposition_11 :
    ∃ C : ℝ, 0 < C ∧ ∀ (m a n : ℕ) (w : ℝ), 0 < w → w ≤ 1 →
      ∀ dagger : Bool, ∃ k : ℕ,
      ∃ c : ConstDepthUnitary.OCircuit (Wires (1+(1+m+a+n)) k) 0,
        c.IsStandard ∧ c.queries = 0 ∧ (k : ℝ) ≤ C*(a+m+1) ∧
        (extraGates c : ℝ) ≤ C*(a+m+1) ∧
        Implements c 1 (ctrl (if dagger then (physical m a n (updates (2^m) a n w)).conjTranspose
          else physical m a n (updates (2^m) a n w))) := by sorry
