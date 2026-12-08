-- Prove2me | Theorems.hex_91.hex_72.Thm_EisertEntQIT_Asymptotic_proposition_2_15
-- name    : EisertEntQIT.Asymptotic.proposition_2_15
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T14:25:18.763812+00:00
-- url     : https://prove2.me/theorems/9172723b-f177-50e9-a881-fb4319eddce1
-- title:
--   Proposition 2.15 — $E_M$ is weakly continuous: $\||\psi\rangle\langle\psi|^{\otimes n}-\sigma_n\|\to0$ implies $\frac1n|E_M(|\psi\rangle\langle\psi|^{\otimes n})-E_M(\sigma_n)|\to0$
-- statement:
--   $E_M$ is weakly continuous: for every $N$, let $\mathcal H=\mathbb C^N\otimes\mathbb C^N$ and $|\psi\rangle\in\mathcal H$ a unit vector, and let $(\sigma_n)_{n\in\mathbb N}$ be a series of states $\sigma_n\in\mathcal S(\mathcal H^{\otimes n})$ with $\lim_{n\to\infty}\||\psi\rangle\langle\psi|^{\otimes n}-\sigma_n\|=0$, where $\|\cdot\|$ is the trace norm. Then
--   $$\lim_{n\to\infty}\frac1n\big|E_M(|\psi\rangle\langle\psi|^{\otimes n})-E_M(\sigma_n)\big|=0,\qquad(2.96)$$
--   where $E_M(\sigma)=\min_{\rho\in\mathcal D_\sigma}S(\sigma\|\rho)$ on $\mathcal H^{\otimes n}$ is taken for the cut Alice's $n$ systems versus Bob's.
--
--   Differences from the source:
--   - encoding: H = ℂ^N ⊗ ℂ^N, H^{⊗n} with Alice holding her n systems and Bob his → matrices indexed by Fin N × Fin N; H^{⊗n} indexed by (Fin n → Fin N) × (Fin n → Fin N) (Alice's n indices, Bob's n indices); states = WildeQIT.IsDensityOperator; reason: Lean convention for finite-dimensional systems; the cut is the book's (Fig. 2.1, p. 31; standing assumption of §2.2.5–2.2.6)
--   - encoding: |ψ⟩ ∈ H with |ψ⟩⟨ψ| a pure state → IsUnitVector ψ (∑ |ψ_i|² = 1); reason: pure states are normalized (p. 8); for ‖ψ‖ ≠ 1 the hypothesis ‖|ψ⟩⟨ψ|^{⊗n} − σ_n‖ → 0 can never hold with states σ_n, so no case is excluded
--   - encoding: series (σ_n)_{n∈ℕ}, n = 1, 2, … → dependent families indexed by all n : ℕ, including n = 0 (the one-point space H^{⊗0}); reason: one extra initial term does not change a limit
--   - encoding: trace norm ‖A‖ = tr|A| = tr√(A†A) (footnote 1, p. 21) → traceNorm A = Re tr (cfc Real.sqrt (Aᴴ * A)); reason: the same quantity; the trace of a PSD matrix is real
--   - encoding: lim_{n→∞} (1/n)|x_n − y_n| = 0 → PerCopyVanishing x y: ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, x_n ≤ y_n + nε ∧ y_n ≤ x_n + nε (in EReal); reason: equivalent for finite values; E_M is finite on states (0 ≤ E_M(σ) ≤ S(σ‖tr_Bσ ⊗ tr_Aσ) < ∞), and the form avoids EReal subtraction (⊤ − ⊤ = ⊥)
--   - encoding: S(σ‖ρ) = tr[σ(log₂σ − log₂ρ)], +∞ when supp σ ⊄ supp ρ → the published WildeQIT.QMemory.qRelEntropy σ ρ (base 2, EReal, ⊤ unless ker ρ ⊆ ker σ); reason: same functional on states; base 2 as on p. 12
--   - encoding: min over D_σ(H^{⊗n}) → infimum (⨅) in EReal; reason: the book's minima are attained (compact feasible sets, lower semicontinuous S), so minimum and infimum coincide; the feasible sets are nonempty on states (they contain tr_B σ ⊗ tr_A σ, resp. the maximally mixed state), so the empty-set value +∞ does not occur
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, Proposition 2.15, p. 39

import Mathlib
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_8f.hex_3c.Def_WildeQIT_QMemory_qRelEntropy
import Definitions.hex_e2.hex_47.Def_EisertEntQIT_Asymptotic_Basic
import Definitions.hex_83.hex_65.Def_EisertEntQIT_Asymptotic_Measures

namespace EisertEntQIT.Asymptotic

/-- **Proposition 2.15** (Eisert, *Entanglement in Quantum Information Theory*,
arXiv:quant-ph/0610253v1, Proposition 2.15, p. 39, PDF 49): "`E_M` is weakly continuous."

For every `N`, on `H = ℂ^N ⊗ ℂ^N`: for every unit vector `|ψ⟩ ∈ H` and every series of states
`σ_n ∈ S(H^{⊗n})` with `lim_{n→∞} ‖|ψ⟩⟨ψ|^{⊗n} − σ_n‖ = 0` (trace norm),
`lim_{n→∞} (1/n)|E_M(|ψ⟩⟨ψ|^{⊗n}) − E_M(σ_n)| = 0` (2.96), the cut on `H^{⊗n}` being Alice's `n`
systems versus Bob's. -/
theorem proposition_2_15 (N : ℕ) :
    IsWeaklyContinuous N (fun _ σ => EisertEntQIT.ModifiedREE.modRelEnt σ) := by sorry

end EisertEntQIT.Asymptotic
