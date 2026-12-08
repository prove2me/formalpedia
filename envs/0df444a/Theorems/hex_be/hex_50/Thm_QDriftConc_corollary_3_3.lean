-- Prove2me | Theorems.hex_be.hex_50.Thm_QDriftConc_corollary_3_3
-- name    : QDriftConc.corollary_3_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:03:08.432922+00:00
-- url     : https://prove2.me/theorems/be50d904-c59a-54ab-9189-76de593d2714
-- title:
--   Corollary 3.3 — $N=\lceil\pi^2/\epsilon\rceil$ steps of Campbell's averaged channel reach diamond distance $\epsilon$ for $H=\frac1n\sum_kZ_k$
-- statement:
--   Let $n\ge1$, $H=\frac1n\sum_{k=1}^nZ_k$ (Eq. (15); $\lambda=1$), $t=\pi$, $U=e^{-i\pi H}$ and $\mathcal U(\rho)=U\rho U^\dagger$. Fix $\epsilon>0$ and set $N=\lceil\pi^2/\epsilon\rceil$. Let
--   $$\mathcal V(\rho)=\frac1n\sum_{k=1}^ne^{-i(\pi/N)Z_k}\,\rho\,e^{i(\pi/N)Z_k}$$
--   be the qDRIFT single-step average channel and $\mathcal V^{N}$ its $N$-fold composition. Then
--   1. $\tfrac12\|\mathcal V^{N}-\mathcal U\|_\diamond\le\epsilon$;
--   2. in particular $\tfrac12\|\mathcal V^{N}(|\psi\rangle\langle\psi|)-U|\psi\rangle\langle\psi|U^\dagger\|_1\le\epsilon$ for every unit vector $\psi$.
--
--   Differences from the source:
--   - reading: 'set N = t²λ²/ϵ ≈ 10/ϵ' (t = π, λ = 1) → N = ⌈π²/ϵ⌉; reason: N must be an integer; π² ≈ 9.87 ≈ 10; the ceiling is the smallest admissible integer at least t²λ²/ϵ
--   - encoding: Z_k = I ⊗ ⋯ ⊗ Z ⊗ ⋯ ⊗ I and Z_p = Z^{p_1} ⊗ ⋯ ⊗ Z^{p_n} on (ℂ²)^{⊗n} → diagonal matrices on ℂ^{2^n} with entry (−1)^{bit k of i}, resp. (−1)^{⟨bits of i, p⟩}; reason: the tensor products are diagonal in the computational basis with exactly these entries (Eq. (D4)); qubit k is binary digit k
--   - encoding: ‖Φ‖⋄ = max over pure |Ψ⟩ on ℂ^d ⊗ ℂ^d of ‖(Φ ⊗ I)(|Ψ⟩⟨Ψ|)‖₁ (Eq. (18), unnormalized) → published QDriftCompiler.diamondNorm: sup over all X on ℂ^d ⊗ ℂ^d with ‖X‖₁ = 1 of ‖(Φ ⊗ id)(X)‖₁, in ℝ≥0∞; ½‖·‖⋄ is diamondNorm/2; reason: for Hermiticity-preserving maps (every difference of channels used here) the supremum over trace-norm-one inputs is attained at a pure state, so the two agree
--   - encoding: n-qubit Hilbert space (ℂ²)^{⊗n} → ℂ^{2^n} (Fin (2^n)), n ≥ 1; reason: same space up to the choice of basis order; every quantity is unitarily invariant
-- source:
--   Chen, Huang, Kueng, Tropp, Concentration for random product formulas, arXiv:2008.11751v4, Corollary 3.3 (p. 8)

import Mathlib
import Definitions.hex_d4.hex_8a.Def_QDriftCompiler_Channels
import Definitions.hex_6e.hex_12.Def_QDriftConc_Basic
import Definitions.hex_35.hex_a8.Def_QDriftConc_QDrift
import Definitions.hex_26.hex_aa.Def_QDriftConc_Models

open scoped Matrix ComplexOrder ENNReal
open MeasureTheory QDriftCompiler

namespace QDriftConc

/-- **Corollary 3.3** (p. 8). Let `H = (1/n) Σ_{k=1}^n Z_k` (Eq. (15); `λ = 1`, `t = π`),
`U = exp(−iπH)`, `ϵ > 0` and `N = ⌈π²/ϵ⌉` (the paper's `N = t²λ²/ϵ ≈ 10/ϵ`). Let
`𝒱(ρ) = (1/n) Σ_k e^{−i(π/N)Z_k} ρ e^{i(π/N)Z_k}` be the qDRIFT single-step average channel.
Then (i) `½‖𝒱^N − 𝒰‖⋄ ≤ ϵ` (`𝒱^N` the `N`-fold composition, `𝒰(ρ) = UρU†`), and in particular
(ii) `½‖𝒱^N(|ψ⟩⟨ψ|) − U|ψ⟩⟨ψ|U†‖₁ ≤ ϵ` for every unit vector `ψ`. -/
theorem corollary_3_3 (n : ℕ) (hn : 1 ≤ n) (ε : ℝ) (hε : 0 < ε) :
    let N : ℕ := ⌈Real.pi ^ 2 / ε⌉₊
    let U : Op (2 ^ n) := hamEvol (hamiltonian (terms15 n)) Real.pi
    let V1 : SuperOp (2 ^ n) :=
      ∑ k : Fin n, ((1 / n : ℝ) : ℂ) • unitaryChannel (hamEvol (pauliZOn n k) (Real.pi / N))
    diamondNorm (V1 ^ N - unitaryChannel U) / 2 ≤ ENNReal.ofReal ε ∧
    ∀ ψ : Fin (2 ^ n) → ℂ, IsUnitVec ψ →
      QAlgorithms.traceNorm ((V1 ^ N) (pureState ψ) - pureState (U *ᵥ ψ)) / 2 ≤ ε := by sorry

end QDriftConc
