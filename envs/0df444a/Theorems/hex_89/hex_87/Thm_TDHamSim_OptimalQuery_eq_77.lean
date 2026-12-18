-- Prove2me | Theorems.hex_89.hex_87.Thm_TDHamSim_OptimalQuery_eq_77
-- name    : TDHamSim.OptimalQuery.eq_77
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:08:39.255247+00:00
-- url     : https://prove2.me/theorems/898798f0-7596-5041-992d-5f00d7002bf3
-- title:
--   Section A.2, eq. (77) — continuous combination of reuse lengths: ‖U_M − Ũ‖ ≤ √(αT)(4eαT/q)^q
-- statement:
--   Let $H$, $M=2^p$ and the HAM-T$_M$ oracle be as in Proposition 11 ($\alpha>0$, $\beta\ge0$, $T>0$), and let $q$ be an integer with $q\ge\max\{1,\alpha T\}$. Let $P_N$ be the operator (28) of the reuse circuit built from the continuous transducer $S=R(I\oplus O)$ (with any unitary $F_N$ having uniform first column), and let $\widetilde U=\sum_{N=1}^{4q}\lambda_NP_N$ with the coefficients $\lambda_N$ of (48)–(50). Then
--   $$\|U_M-\widetilde U\|\le\sqrt{\alpha T}\Bigl(\frac{4e\alpha T}{q}\Bigr)^q .$$
--
--   Differences from the source:
--   - encoding: n-qubit system S, a-qubit ancilla A, time register T, operator (spectral) norms → bit-string bases Bits n, Bits a, Fin J, finite coordinate matrices Mat and vectors Ket, spectral norm opNorm (the published TDHamSim.QueryOptimal model); reason: a change of coordinates covering every source instance
--   - encoding: H_priv = L²([0,T]) ⊗ H_A ⊗ H_S with generalized time kets |t⟩_T → the Bochner space L²([0,T]; Ket (Bits a × Bits n)) (MeasureTheory.Lp, measure volume restricted to [0,T]); operators written on representatives and returned to L² by ofFun; reason: the standard identification L²([0,T]) ⊗ K ≅ L²([0,T]; K); every function built is square integrable, so ofFun never takes its 0 branch
--   - encoding: the ⌈log₂ N⌉-qubit reuse register K (first N labels used, identity on the others) with the flag encoding of Convention 1 → the invariant span C^N of the first N labels, a state Fin N → (public × private); P_N as the matrix whose columns are P_N applied to basis vectors; reason: p. 15: every reuse operation preserves that span and the input |0⟩_K lies in it, so the compression (28) is unchanged; P_N is linear
--   - reading: "Choose a unitary F_N on K satisfying F_N|0⟩_K = N^{−1/2} Σ_ℓ |ℓ⟩_K" (p. 15) → the statement holds for every unitary F_N with that first column (IsUniformPrep); reason: the paper leaves the completion of F_N free; the claim is made for whichever choice is made
-- source:
--   Chen, Gao, Wang, Zhou, Time-Dependent Hamiltonian Simulation with Optimal Query Complexity, arXiv:2608.06094v1, Section A.2, eq. (77), p. 34

import Definitions.hex_07.hex_03.Def_TDHamSim_OptimalQuery_Continuous

open scoped Matrix.Norms.L2Operator

namespace TDHamSim.OptimalQuery

open TDHamSim.QueryOptimal TDHamSim.OptimalQuery.Continuous

/-- Section A.2, eq. (77), arXiv:2608.06094v1, p. 34: for every integer `q ≥ max{1, αT}` and every
`M = 2^p`, with `P_N` the reuse operators (28) of the continuous transducer `S = R(I ⊕ O)` and
`Ũ = Σ_{N=1}^{4q} λ_N P_N`, `‖U_M − Ũ‖ ≤ √(αT) (4eαT/q)^q`. -/
theorem eq_77 {a n : ℕ} (p q : ℕ) (H : ℝ → Mat (Bits n))
    (O : Fin (2 ^ p) → Mat (Bits a × Bits n)) (α β T : ℝ)
    (hα : 0 < α) (hβ : 0 ≤ β) (hT : 0 < T) (hH : IsHamiltonian H α β T)
    (hO : IsHAMT H α T O) (hq : 1 ≤ q) (hαT : α * T ≤ q)
    (Fs : (N : ℕ) → Matrix (Fin N) (Fin N) ℂ) (hFs : ∀ r : ℕ, IsUniformPrep (Fs (r + 1))) :
    opNorm (UM H T p - contUTilde q α T O Fs) ≤
      Real.sqrt (α * T) * (4 * Real.exp 1 * α * T / q) ^ q := by sorry

end TDHamSim.OptimalQuery
