-- Prove2me | Theorems.hex_92.hex_c1.Thm_TDHamSim_OptimalQuery_proposition_7
-- name    : TDHamSim.OptimalQuery.proposition_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:07:12.502473+00:00
-- url     : https://prove2.me/theorems/92c127e1-e81c-5c4e-b4d6-346d440355cb
-- title:
--   Proposition 7 — Σλ_N = 1, Λ = 2 − 2^{1−q} < 2 and ‖U^C − Ũ‖ ≤ √(αT)(12eαT/q)^q for Ũ = Σ_{N=1}^{4q} λ_N P_N
-- statement:
--   Let $H$ and a HAM-T oracle of Definition 3 satisfy the standing assumptions ($\alpha>0$, $\beta\ge0$, $T>0$). Let $q$ be an integer with $q\ge\max\{1,\alpha T\}$ and $J=2^m\ge q$, that is $w=\alpha T/J\le\alpha T/q$. Let $\lambda_1,\dots,\lambda_{4q}$ be the coefficients of (48)–(50) (with $e_{4q}=0$), and $\Lambda=\sum_N|\lambda_N|$. Let $\widetilde U=\sum_{N=1}^{4q}\lambda_NP_N$, where $P_N$ is computed from the reuse circuit of Section 5 with any unitary $F_N$ having uniform first column. Then
--   $$\sum_{N=1}^{4q}\lambda_N=1,\qquad \Lambda=2-2^{1-q}<2,\qquad \|U^C-\widetilde U\|\le\sqrt{\alpha T}\Bigl(\frac{12e\alpha T}{q}\Bigr)^q .$$
--
--   Differences from the source:
--   - encoding: n-qubit system S, a-qubit ancilla A, time register T, operator (spectral) norms → bit-string bases Bits n, Bits a, Fin J, finite coordinate matrices Mat and vectors Ket, spectral norm opNorm (the published TDHamSim.QueryOptimal model); reason: a change of coordinates covering every source instance
--   - encoding: the ⌈log₂ N⌉-qubit reuse register K (first N labels used, identity on the others) with the flag encoding of Convention 1 → the invariant span C^N of the first N labels, a state Fin N → (public × private); P_N as the matrix whose columns are P_N applied to basis vectors; reason: p. 15: every reuse operation preserves that span and the input |0⟩_K lies in it, so the compression (28) is unchanged; P_N is linear
--   - reading: "Choose a unitary F_N on K satisfying F_N|0⟩_K = N^{−1/2} Σ_ℓ |ℓ⟩_K" (p. 15) → the statement holds for every unitary F_N with that first column (IsUniformPrep); reason: the paper leaves the completion of F_N free; the claim is made for whichever choice is made
--   - encoding: w ≤ αT/q → q ≤ 2^m (J ≥ q); reason: w = αT/J, so the two conditions are equivalent (p. 21)
--   - encoding: each P_N on its own ⌈log₂ N⌉-qubit register (Section 5) → each P_N on the span C^N of its own reuse register; reason: Section 7.2 (p. 23): the span of the first N labels is invariant and the restriction is the original V_N, so the P_N agree
-- source:
--   Chen, Gao, Wang, Zhou, Time-Dependent Hamiltonian Simulation with Optimal Query Complexity, arXiv:2608.06094v1, Proposition 7, p. 22

import Definitions.hex_d2.hex_97.Def_TDHamSim_OptimalQuery_Reuse

open scoped Matrix.Norms.L2Operator

namespace TDHamSim.OptimalQuery

open TDHamSim.QueryOptimal

/-- Proposition 7 (Combination of reuse lengths), arXiv:2608.06094v1, p. 22: for an integer
`q ≥ max{1, αT}` and `J = 2^m ≥ q` (i.e. `w ≤ αT/q`), the coefficients `λ_N` of (48)–(50) satisfy
`Σ_{N=1}^{4q} λ_N = 1`, `Λ = Σ_N |λ_N| = 2 − 2^{1−q} < 2`, and `Ũ = Σ_{N=1}^{4q} λ_N P_N` built from
the reuse operators of Section 5 obeys `‖U^C − Ũ‖ ≤ √(αT) (12eαT/q)^q`. -/
theorem proposition_7 {n a : ℕ} (m q : ℕ) (H : ℝ → Mat (Bits n))
    (O : Fin (2 ^ m) → Mat (Bits a × Bits n)) (α β T : ℝ)
    (hα : 0 < α) (hβ : 0 ≤ β) (hT : 0 < T) (hH : IsHamiltonian H α β T)
    (hO : IsHAMT H α T O) (hq : 1 ≤ q) (hαT : α * T ≤ q) (hJ : q ≤ 2 ^ m)
    (Fs : (N : ℕ) → Matrix (Fin N) (Fin N) ℂ) (hFs : ∀ r : ℕ, IsUniformPrep (Fs (r + 1))) :
    (∑ r ∈ Finset.range (4 * q), lambda q (r + 1)) = 1 ∧
      normalization q = 2 - (2 : ℝ) ^ (1 - (q : ℤ)) ∧ normalization q < 2 ∧
      opNorm (cayleyProduct H α T (2 ^ m) - cayleyUTilde q (stepWeight α T (2 ^ m)) O Fs) ≤
        Real.sqrt (α * T) * (12 * Real.exp 1 * α * T / q) ^ q := by sorry

end TDHamSim.OptimalQuery
