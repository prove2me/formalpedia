-- Prove2me | Theorems.hex_52.hex_04.Thm_QDriftConc_lemma_3_2
-- name    : QDriftConc.lemma_3_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:03:10.420259+00:00
-- url     : https://prove2.me/theorems/52041881-ddf0-5d51-b4b7-2a802f849b1a
-- title:
--   Lemma 3.2 — fewer than $n/2$ single-qubit gates cannot approximate $e^{-i\pi H}$, $H=\frac1n\sum_kZ_k$
-- statement:
--   Let $n$ be even, $H=\frac1n\sum_{k=1}^nZ_k$ (Eq. (15)) and $U=e^{-i\pi H}$. For every $N$ with $N<n/2$ and every choice of qubits $k(1),\dots,k(N)$, the product formula $V=V_N\cdots V_1$ with $V_i=\exp(-i\tfrac{\pi}{N}Z_{k(i)})$ admits a unit vector $\psi$ with
--   $$\tfrac12\big\|V|\psi\rangle\langle\psi|V^\dagger-U|\psi\rangle\langle\psi|U^\dagger\big\|_1=1 .$$
--
--   Differences from the source:
--   - generalization: N < n/2 elementary gates (N ≥ 1 implicit) → every N with 2N < n, including N = 0 (V = I); reason: for N = 0 the claim is the same with the empty product; the gate angle never enters
--   - encoding: Z_k = I ⊗ ⋯ ⊗ Z ⊗ ⋯ ⊗ I and Z_p = Z^{p_1} ⊗ ⋯ ⊗ Z^{p_n} on (ℂ²)^{⊗n} → diagonal matrices on ℂ^{2^n} with entry (−1)^{bit k of i}, resp. (−1)^{⟨bits of i, p⟩}; reason: the tensor products are diagonal in the computational basis with exactly these entries (Eq. (D4)); qubit k is binary digit k
--   - encoding: n-qubit Hilbert space (ℂ²)^{⊗n} → ℂ^{2^n} (Fin (2^n)), n ≥ 1; reason: same space up to the choice of basis order; every quantity is unitarily invariant
-- source:
--   Chen, Huang, Kueng, Tropp, Concentration for random product formulas, arXiv:2008.11751v4, Lemma 3.2 (p. 8)

import Mathlib
import Definitions.hex_d4.hex_8a.Def_QDriftCompiler_Channels
import Definitions.hex_6e.hex_12.Def_QDriftConc_Basic
import Definitions.hex_35.hex_a8.Def_QDriftConc_QDrift
import Definitions.hex_26.hex_aa.Def_QDriftConc_Models

open scoped Matrix ComplexOrder ENNReal
open MeasureTheory QDriftCompiler

namespace QDriftConc

/-- **Lemma 3.2** (p. 8). Let `n` be even, `H = (1/n) Σ_{k=1}^n Z_k` (Eq. (15)) and
`U = exp(−iπH)`. For every `N < n/2` and every choice of qubits `k(1), …, k(N)`, the product
`V = V_N ⋯ V_1` of the gates `V_i = exp(−i(π/N) Z_{k(i)})` has an input state `|ψ⟩` with
`½‖V|ψ⟩⟨ψ|V† − U|ψ⟩⟨ψ|U†‖₁ = 1`. -/
theorem lemma_3_2 (n : ℕ) (hn : Even n) (N : ℕ) (hN : 2 * N < n) (k : Fin N → Fin n) :
    ∃ ψ : Fin (2 ^ n) → ℂ, IsUnitVec ψ ∧
      QAlgorithms.traceNorm
          (pureState (prodRev (fun i => hamEvol (pauliZOn n (k i)) (Real.pi / N)) *ᵥ ψ) -
            pureState (hamEvol (hamiltonian (terms15 n)) Real.pi *ᵥ ψ)) / 2 = 1 := by sorry

end QDriftConc
