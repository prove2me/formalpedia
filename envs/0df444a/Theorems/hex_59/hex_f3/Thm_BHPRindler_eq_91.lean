-- Prove2me | Theorems.hex_59.hex_f3.Thm_BHPRindler_eq_91
-- name    : BHPRindler.eq_91
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:56:28.13404+00:00
-- url     : https://prove2.me/theorems/59f34742-0c2f-5795-a1a6-45ff5958a068
-- title:
--   Eq. (91) — quantum capacity of the qudit Unruh channel: $Q(\mathcal E)=H(A)_\rho-H(C)_\rho=T_{d,z}\sum_{k\ge1}\binom{d+k-1}{k}kz^{k-1}\log\frac{d+k-1}k$
-- statement:
--   For every integer $d\ge2$ and every $0\le z<1$ ($z=\tanh^2r$), the quantum capacity (Definition 1, operational, qubits per use) of the qudit Unruh channel $\mathcal E$ with input the $d$-rail space $\mathbb C^d$ and output $\bigoplus_{k\ge1}\mathrm{Sym}^k(\mathbb C^d)$ equals the coherent information at the maximally mixed input, $H(A)_\rho-H(C)_\rho$ with $\rho_A=\mathcal E(\pi_A)$, $\rho_C=\mathcal E_c(\pi_A)$ (both entropies finite), and
--   $$Q(\mathcal E)=H(A)_\rho-H(C)_\rho=T_{d,z}\sum_{k=1}^\infty\binom{d+k-1}{k}k\,z^{k-1}\log_2\frac{d+k-1}{k},\qquad T_{d,z}=\tfrac1d(1-z)^{d+1},$$
--   the series being convergent.
--
--   Differences from the source:
--   - reading: log → Real.logb 2; reason: capacities are in qubits/bits per channel use (Figs. 6–8, standing assumption)
--   - encoding: series Σ_{k=1}^∞ → tsum over k′ = k − 1 ∈ ℕ with Summable asserted; reason: reindexing; convergence is concluded, never assumed
--   - encoding: entropies of infinite-dimensional states (real numbers in the paper) → DepolGaussian.vnEntropy ∈ [0, ∞] with finiteness (≠ ⊤) concluded and .toReal taken; reason: the conclusion asserts finiteness, so toReal carries no junk value
--   - reading: T_{d,z} = 1/d(1 − z)^{d+1} → Tdz d z = (1/d)·(1 − z)^{d+1}; reason: this is what normalizes (86): T Σ C(d+k−1,k) k z^{k−1} = 1
--   - encoding: capacity = supremum of achievable rates, codes with ⌊nQ⌋ qubits → sSup in EReal of the real achievable rates, ⌊nQ⌋ as Nat.floor (every rate ≤ 0 is achieved by the trivial 0-qubit code); reason: Lean convention; the set is nonempty and the value is the same; EReal avoids the junk value of a real sSup
--   - encoding: Definition 11: E(ψ) = Tr_C U ψ U† with U = ⊗ᵢ U_{AᵢCᵢ}(r) on the full Fock space → E(ρ) = Tr_C(VρV†) with V the isometry (50)/(74) from the d-rail input ℂ^d into ℓ²(⊕_{k≥1}Sym^k ⊗ ⊕_{k≥0}Sym^k), extended linearly to mixed inputs; reason: the channel is only applied to the d-rail input (44), where (47)–(50) give exactly this action; z = tanh² r, (1−z)^{(d+1)/2} = 1/cosh^{d+1} r
-- source:
--   Brádler, Hayden, Panangaden, Quantum Communication in Rindler Spacetime, arXiv:1007.0997v3, Eq. (91), p. 32

import Mathlib
import Definitions.hex_e7.hex_b3.Def_BHPRindler_SymRep

open Matrix Filter Topology
open scoped Kronecker ComplexOrder ComplexConjugate

namespace BHPRindler

/-- **Eq. (91)** (arXiv:1007.0997v3, p. 32). For `d ≥ 2` and `0 ≤ z < 1`, the quantum capacity
(Definition 1) of the qudit Unruh channel equals the coherent information at the maximally mixed
input, `H(A)_ρ − H(C)_ρ` (`ρ_A = E(π_A)`, `ρ_C = E_c(π_A)`, both entropies finite), which equals
`T_{d,z} ∑_{k≥1} C(d+k−1,k) k z^{k−1} log₂((d+k−1)/k)` (a convergent series;
`T_{d,z} = (1/d)(1−z)^{d+1}`; reindexed by `k = k' + 1` in `unruhTerm`). -/
theorem eq_91 (d : ℕ) (hd : 2 ≤ d) (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z < 1) :
    Summable (unruhTerm d z) ∧
    DepolGaussian.vnEntropy (rhoA d z) ≠ ⊤ ∧ DepolGaussian.vnEntropy (rhoC d z) ≠ ⊤ ∧
    quantumCapacity (unruhFam d z) =
      (((DepolGaussian.vnEntropy (rhoA d z)).toReal -
        (DepolGaussian.vnEntropy (rhoC d z)).toReal : ℝ) : EReal) ∧
    (DepolGaussian.vnEntropy (rhoA d z)).toReal - (DepolGaussian.vnEntropy (rhoC d z)).toReal =
      Tdz d z * ∑' k, unruhTerm d z k := by sorry

end BHPRindler
