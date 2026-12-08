-- Prove2me | Theorems.hex_ad.hex_fa.Thm_TDHamSim_OptimalQuery_time_independent
-- name    : TDHamSim.OptimalQuery.time_independent
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:02:09.799382+00:00
-- url     : https://prove2.me/theorems/adfaa4d6-31b8-5fdd-baa1-b43dfabac50c
-- title:
--   Section 1.1, alternative time-independent construction — 12q queries to a Hermitian block-encoding of H/α simulate e^{−iHT} to full-state error ε
-- statement:
--   There is a universal constant $C>0$ such that the following holds for every $n$, $a$, $\alpha>0$, $T>0$ and $0<\varepsilon\le1/2$. There exist a natural number
--   $$q\le C\Bigl(\alpha T+\frac{\log(1/\varepsilon)}{\log(e+\log(1/\varepsilon)/(\alpha T))}\Bigr),$$
--   a number of auxiliary wires (register $W$) and one fixed oracle circuit $U_{\rm sim}$ such that:
--   - its ordinary gates are arbitrary one- and two-qubit unitaries;
--   - it makes exactly $12q$ queries to the controlled oracle $\mathrm{ctrl}(O)$;
--   - for every Hermitian $H$ on $\mathbb C^{2^n}$ with $\|H\|\le\alpha$, every Hermitian unitary $O$ on $\mathcal H_A\otimes\mathcal H_S$ with $(\langle0|_A\otimes I)O(|0\rangle_A\otimes I)=H/\alpha$, and every unit $\psi$,
--   $$\bigl\|U_{\rm sim}(|0\rangle_W\otimes\psi)-|0\rangle_W\otimes e^{-iHT}\psi\bigr\|\le\varepsilon .$$
--
--   The circuit is chosen before $H$ and $O$.
--
--   Differences from the source:
--   - encoding: n-qubit system S, a-qubit ancilla A, time register T, operator (spectral) norms → bit-string bases Bits n, Bits a, Fin J, finite coordinate matrices Mat and vectors Ket, spectral norm opNorm (the published TDHamSim.QueryOptimal model); reason: a change of coordinates covering every source instance
--   - reading: "a different query-optimal algorithm for time-independent Hamiltonian simulation" → the query upper bound q ≤ C·qStar α T ε with exactly 12q queries and full-state error ε; no lower bound; reason: optimality is the quoted lower bound (1) of [LC19, GSLW19] (p. 2), not a result of this paper; the paragraph claims no gate count
--   - reading: "For H(t) ≡ H, the same framework also applies" (access to H through HAM-T, Definition 3) → one Hermitian unitary O with exact compression H/α, queried as ctrl(O) = the published controlledHAMT on a one-point time grid (m = 0: control, A and S wires); reason: for H(t) ≡ H every block of Definition 3 is a Hermitian block-encoding of H/α (footnote 1, p. 10), and a HAM-T query with equal blocks is I_T ⊗ O, one query to O
--   - reading: O(·) in the query count → one universal constant C > 0 chosen before n, a, α, T, ε, H and O; the circuit is chosen before H and O; reason: as for Theorem 9 (p. 26)
--   - encoding: e^{−iHT} → NormedSpace.exp ((−(i·T)) • H); reason: the matrix exponential
-- source:
--   Chen, Gao, Wang, Zhou, Time-Dependent Hamiltonian Simulation with Optimal Query Complexity, arXiv:2608.06094v1, Section 1.1, alternative time-independent construction, p. 3

import Definitions.hex_d9.hex_d0.Def_TDHamSim_QueryOptimal_Resources

open scoped Matrix.Norms.L2Operator

namespace TDHamSim.OptimalQuery

open TDHamSim.QueryOptimal

/-- Section 1.1, alternative time-independent construction, arXiv:2608.06094v1, p. 3: a universal
constant `C` chosen before every parameter; for every `n, a`, `α > 0`, `T > 0`, `0 < ε ≤ 1/2` there
are `q ≤ C(αT + log(1/ε)/log(e + log(1/ε)/(αT)))`, `kW` auxiliary wires and one fixed oracle circuit
of one- and two-qubit gates with exactly `12q` queries to the controlled oracle `ctrl(O)` (a
controlled HAM-T on a one-point time grid, `m = 0`) that simulates `e^{−iHT}` to full-state error
`ε` for every Hermitian `H` with `‖H‖ ≤ α` and every Hermitian unitary `O` block-encoding `H/α`. -/
theorem time_independent :
    ∃ C : ℝ, 0 < C ∧ ∀ (n a : ℕ) (α T ε : ℝ),
      0 < α → 0 < T → 0 < ε → ε ≤ 1 / 2 →
      ∃ q kW : ℕ, ∃ c : ConstDepthUnitary.OCircuit (Wires n kW) (1 + 0 + a + n),
        c.IsStandard ∧ c.queries = 12 * q ∧ (q : ℝ) ≤ C * qStar α T ε ∧
        ∀ (H : Mat (Bits n)) (O : Mat (Bits a × Bits n)),
          H.IsHermitian → opNorm H ≤ α → O.IsHermitian → IsUnitary O →
          (∀ x y, O ((fun _ => false), x) ((fun _ => false), y) = (α : ℂ)⁻¹ * H x y) →
          Simulates c (controlledHAMT (m := 0) (fun _ => O))
            (NormedSpace.exp ((-(Complex.I * (T : ℂ))) • H)) ε := by sorry

end TDHamSim.OptimalQuery
