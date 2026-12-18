-- Prove2me | Theorems.hex_bf.hex_c3.Thm_TDHamSim_OptimalQuery_proposition_12
-- name    : TDHamSim.OptimalQuery.proposition_12
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:07:58.214591+00:00
-- url     : https://prove2.me/theorems/bfc3c9f1-4117-5931-b3d6-25d6ca5e526c
-- title:
--   Proposition 12 — factorial bound for the continuous transducer: ‖Q^q‖ ≤ (4eαT/q)^q for every integer q ≥ max{1, αT}
-- statement:
--   Let $H$, $M=2^p$ and the HAM-T$_M$ oracle be as in Proposition 11 ($\alpha>0$, $\beta\ge0$, $T>0$). Let $A$ be the private-to-private block of the continuous transducer $S=R(I\oplus O)$ and $Q=(I+A^2)/2$ on $L^2([0,T];\mathcal H_A\otimes\mathcal H_S)$. For every integer $q\ge\max\{1,\alpha T\}$,
--   $$\|Q^q\|\le\Bigl(\frac{4e\alpha T}{q}\Bigr)^q .$$
--
--   Differences from the source:
--   - encoding: n-qubit system S, a-qubit ancilla A, time register T, operator (spectral) norms → bit-string bases Bits n, Bits a, Fin J, finite coordinate matrices Mat and vectors Ket, spectral norm opNorm (the published TDHamSim.QueryOptimal model); reason: a change of coordinates covering every source instance
--   - encoding: H_priv = L²([0,T]) ⊗ H_A ⊗ H_S with generalized time kets |t⟩_T → the Bochner space L²([0,T]; Ket (Bits a × Bits n)) (MeasureTheory.Lp, measure volume restricted to [0,T]); operators written on representatives and returned to L² by ofFun; reason: the standard identification L²([0,T]) ⊗ K ≅ L²([0,T]; K); every function built is square integrable, so ofFun never takes its 0 branch
--   - encoding: ‖Q^q‖ ≤ (4eαT/q)^q (operator norm) → ‖Q^[q] f‖ ≤ (4eαT/q)^q ‖f‖ for every f ∈ L²; reason: the definition of the operator norm of the linear operator Q^q
-- source:
--   Chen, Gao, Wang, Zhou, Time-Dependent Hamiltonian Simulation with Optimal Query Complexity, arXiv:2608.06094v1, Proposition 12, p. 34

import Definitions.hex_07.hex_03.Def_TDHamSim_OptimalQuery_Continuous

open scoped Matrix.Norms.L2Operator

namespace TDHamSim.OptimalQuery

open TDHamSim.QueryOptimal TDHamSim.OptimalQuery.Continuous

/-- Proposition 12 (Factorial bound for the continuous transducer), arXiv:2608.06094v1, p. 34:
for every integer `q ≥ max{1, αT}`, `Q = (I + A²)/2` (with `A` the private block of
`S = R(I ⊕ O)`) satisfies `‖Q^q‖ ≤ (4eαT/q)^q` on `L²([0,T]; H_A ⊗ H_S)`, stated as
`‖Q^q f‖ ≤ (4eαT/q)^q ‖f‖` for every `f`. -/
theorem proposition_12 {a n : ℕ} (p q : ℕ) (H : ℝ → Mat (Bits n))
    (O : Fin (2 ^ p) → Mat (Bits a × Bits n)) (α β T : ℝ)
    (hα : 0 < α) (hβ : 0 ≤ β) (hT : 0 < T) (hH : IsHamiltonian H α β T)
    (hO : IsHAMT H α T O) (hq : 1 ≤ q) (hαT : α * T ≤ q) :
    ∀ f : L2 a n T,
      ‖(contQ α T O)^[q] f‖ ≤ (4 * Real.exp 1 * α * T / q) ^ q * ‖f‖ := by sorry

end TDHamSim.OptimalQuery
