-- Prove2me | Theorems.hex_a4.hex_94.Thm_TDHamSim_OptimalQuery_lemma_4
-- name    : TDHamSim.OptimalQuery.lemma_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:05:10.192587+00:00
-- url     : https://prove2.me/theorems/a494d10a-aa15-5195-a0f5-aa0c2457d83c
-- title:
--   Lemma 4 — reuse error identity U^C − P_N = C G_N(A) Γ for every N ≥ 1, P_N computed from the reuse circuit (27)-(28)
-- statement:
--   Let $H$ satisfy the standing assumptions ($\alpha>0$, $\beta\ge0$, $T>0$), let $J=2^m$ with $0<w=\alpha T/J\le1$, and let $O_0,\dots,O_{J-1}$ be a HAM-T oracle of Definition 3 for $H$. Let $S=S^\circ(I\oplus\text{HAM-T})=\begin{pmatrix}D&C\\B&A\end{pmatrix}$ be the one-query Cayley transducer, $\Gamma$ its catalyst map and $U^C$ the Cayley product. For every $N\ge1$ and every unitary $F_N$ with $F_N|0\rangle=N^{-1/2}\sum_{\ell<N}|\ell\rangle$, the operator $P_N$ computed from the reuse circuit $V_N$ of (27)–(28) satisfies
--   $$U^C-P_N=C\,G_N(A)\,\Gamma,\qquad G_N(z)=N^{-1}\sum_{b<N}z^b .$$
--
--   Differences from the source:
--   - encoding: n-qubit system S, a-qubit ancilla A, time register T, operator (spectral) norms → bit-string bases Bits n, Bits a, Fin J, finite coordinate matrices Mat and vectors Ket, spectral norm opNorm (the published TDHamSim.QueryOptimal model); reason: a change of coordinates covering every source instance
--   - encoding: the ⌈log₂ N⌉-qubit reuse register K (first N labels used, identity on the others) with the flag encoding of Convention 1 → the invariant span C^N of the first N labels, a state Fin N → (public × private); P_N as the matrix whose columns are P_N applied to basis vectors; reason: p. 15: every reuse operation preserves that span and the input |0⟩_K lies in it, so the compression (28) is unchanged; P_N is linear
--   - reading: "Choose a unitary F_N on K satisfying F_N|0⟩_K = N^{−1/2} Σ_ℓ |ℓ⟩_K" (p. 15) → the statement holds for every unitary F_N with that first column (IsUniformPrep); reason: the paper leaves the completion of F_N free; the claim is made for whichever choice is made
-- source:
--   Chen, Gao, Wang, Zhou, Time-Dependent Hamiltonian Simulation with Optimal Query Complexity, arXiv:2608.06094v1, Lemma 4, p. 16

import Definitions.hex_d2.hex_97.Def_TDHamSim_OptimalQuery_Reuse

open scoped Matrix.Norms.L2Operator

namespace TDHamSim.OptimalQuery

open TDHamSim.QueryOptimal

/-- Lemma 4 (Reuse error identity), arXiv:2608.06094v1, p. 16: for every reuse length `N ≥ 1` and
every unitary `F_N` with uniform first column, the operator `P_N` computed from the reuse circuit
(27)–(28) of the one-query Cayley transducer satisfies `U^C − P_N = C G_N(A) Γ`. -/
theorem lemma_4 {n a : ℕ} (m N : ℕ) [NeZero N] (H : ℝ → Mat (Bits n))
    (O : Fin (2 ^ m) → Mat (Bits a × Bits n)) (α β T : ℝ)
    (hα : 0 < α) (hβ : 0 ≤ β) (hT : 0 < T) (hw : stepWeight α T (2 ^ m) ≤ 1)
    (hH : IsHamiltonian H α β T) (hO : IsHAMT H α T O)
    (F : Matrix (Fin N) (Fin N) ℂ) (hF : IsUniformPrep F) :
    cayleyProduct H α T (2 ^ m) - cayleyReuseP N (stepWeight α T (2 ^ m)) O F =
      crossBlock (stepWeight α T (2 ^ m)) O * G N (privateBlock (stepWeight α T (2 ^ m)) O) *
        gamma H α T O := by sorry

end TDHamSim.OptimalQuery
