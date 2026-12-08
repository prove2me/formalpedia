-- Prove2me | Theorems.hex_4c.hex_8f.Thm_EisertEntQIT_Asymptotic_lemma_2_16
-- name    : EisertEntQIT.Asymptotic.lemma_2_16
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T14:25:18.567807+00:00
-- url     : https://prove2.me/theorems/4c8fe265-0f9d-51e1-b6f5-1ee82138f351
-- title:
--   Lemma 2.16 — for pure $|\phi_n\rangle$ locally identical to $\sigma_n$ and close to $\sigma_n$ and to $|\psi\rangle\langle\psi|^{\otimes n}$, $|E_M(|\phi_n\rangle\langle\phi_n|)-E_M(\sigma_n)|/n\to0$
-- statement:
--   Let $\mathcal H=\mathbb C^N\otimes\mathbb C^N$ and $|\psi\rangle\in\mathcal H$ a unit vector. Let $\sigma_n\in\mathcal S(\mathcal H^{\otimes n})$ be states with $\lim_{n\to\infty}\||\psi\rangle\langle\psi|^{\otimes n}-\sigma_n\|=0$ (trace norm). Let $|\phi_n\rangle\in\mathcal H^{\otimes n}$ be unit vectors with
--   $$\operatorname{tr}_A[|\phi_n\rangle\langle\phi_n|]=\operatorname{tr}_A[\sigma_n],\quad \operatorname{tr}_B[|\phi_n\rangle\langle\phi_n|]=\operatorname{tr}_B[\sigma_n]\qquad(2.104)$$
--   for all $n$, and
--   $$\lim_{n\to\infty}\||\phi_n\rangle\langle\phi_n|-|\psi\rangle\langle\psi|^{\otimes n}\|=0,\quad \lim_{n\to\infty}\||\phi_n\rangle\langle\phi_n|-\sigma_n\|=0.\qquad(2.105)$$
--   Then $\lim_{n\to\infty}|E_M(|\phi_n\rangle\langle\phi_n|)-E_M(\sigma_n)|/n=0$ (2.106). The cut on $\mathcal H^{\otimes n}$ is Alice's $n$ systems versus Bob's.
--
--   Differences from the source:
--   - encoding: H = ℂ^N ⊗ ℂ^N, H^{⊗n} with Alice holding her n systems and Bob his → matrices indexed by Fin N × Fin N; H^{⊗n} indexed by (Fin n → Fin N) × (Fin n → Fin N) (Alice's n indices, Bob's n indices); states = WildeQIT.IsDensityOperator; reason: Lean convention for finite-dimensional systems; the cut is the book's (Fig. 2.1, p. 31; standing assumption of §2.2.5–2.2.6)
--   - encoding: |ψ⟩ ∈ H with |ψ⟩⟨ψ| a pure state → IsUnitVector ψ (∑ |ψ_i|² = 1); reason: pure states are normalized (p. 8); for ‖ψ‖ ≠ 1 the hypothesis ‖|ψ⟩⟨ψ|^{⊗n} − σ_n‖ → 0 can never hold with states σ_n, so no case is excluded
--   - encoding: |φ_n⟩ ∈ H^{⊗n}, pure states |φ_n⟩⟨φ_n| → φ n a unit vector on (Fin n → Fin N) × (Fin n → Fin N), pureState (φ n); reason: pure states are normalized; same instances
--   - encoding: series (σ_n)_{n∈ℕ}, n = 1, 2, … → dependent families indexed by all n : ℕ, including n = 0 (the one-point space H^{⊗0}); reason: one extra initial term does not change a limit
--   - encoding: trace norm ‖A‖ = tr|A| = tr√(A†A) (footnote 1, p. 21) → traceNorm A = Re tr (cfc Real.sqrt (Aᴴ * A)); reason: the same quantity; the trace of a PSD matrix is real
--   - encoding: lim_{n→∞} (1/n)|x_n − y_n| = 0 → PerCopyVanishing x y: ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, x_n ≤ y_n + nε ∧ y_n ≤ x_n + nε (in EReal); reason: equivalent for finite values; E_M is finite on states (0 ≤ E_M(σ) ≤ S(σ‖tr_Bσ ⊗ tr_Aσ) < ∞), and the form avoids EReal subtraction (⊤ − ⊤ = ⊥)
--   - encoding: S(σ‖ρ) = tr[σ(log₂σ − log₂ρ)], +∞ when supp σ ⊄ supp ρ → the published WildeQIT.QMemory.qRelEntropy σ ρ (base 2, EReal, ⊤ unless ker ρ ⊆ ker σ); reason: same functional on states; base 2 as on p. 12
--   - encoding: min over D_σ(H^{⊗n}) → infimum (⨅) in EReal; reason: the book's minima are attained (compact feasible sets, lower semicontinuous S), so minimum and infimum coincide; the feasible sets are nonempty on states (they contain tr_B σ ⊗ tr_A σ, resp. the maximally mixed state), so the empty-set value +∞ does not occur
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, Lemma 2.16, p. 40–41

import Mathlib
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_8f.hex_3c.Def_WildeQIT_QMemory_qRelEntropy
import Definitions.hex_e2.hex_47.Def_EisertEntQIT_Asymptotic_Basic
import Definitions.hex_83.hex_65.Def_EisertEntQIT_Asymptotic_Measures

namespace EisertEntQIT.Asymptotic

open WildeQIT Filter Topology

/-- **Lemma 2.16** (Eisert, *Entanglement in Quantum Information Theory*,
arXiv:quant-ph/0610253v1, Lemma 2.16, pp. 40–41, PDF 50–51).

Let `H = ℂ^N ⊗ ℂ^N` and `|ψ⟩ ∈ H` a unit vector. Let `σ_n ∈ S(H^{⊗n})` be states with
`lim ‖|ψ⟩⟨ψ|^{⊗n} − σ_n‖ = 0`, and `|φ_n⟩ ∈ H^{⊗n}` unit vectors with
`tr_A[|φ_n⟩⟨φ_n|] = tr_A[σ_n]`, `tr_B[|φ_n⟩⟨φ_n|] = tr_B[σ_n]` (2.104) and
`lim ‖|φ_n⟩⟨φ_n| − |ψ⟩⟨ψ|^{⊗n}‖ = 0`, `lim ‖|φ_n⟩⟨φ_n| − σ_n‖ = 0` (2.105) (trace norm; cut:
Alice's `n` systems versus Bob's). Then `lim_{n→∞} |E_M(|φ_n⟩⟨φ_n|) − E_M(σ_n)|/n = 0` (2.106). -/
theorem lemma_2_16 (N : ℕ) (ψ : Fin N × Fin N → ℂ) (hψ : EisertEntQIT.ModifiedREE.IsUnitVector ψ)
    (σ : (n : ℕ) → Matrix ((Fin n → Fin N) × (Fin n → Fin N))
      ((Fin n → Fin N) × (Fin n → Fin N)) ℂ)
    (hσ : ∀ n, IsDensityOperator (σ n))
    (hσψ : Tendsto (fun n => EisertEntQIT.Negativity.traceNorm (EisertEntQIT.ModifiedREE.pureState (vecPow n ψ) - σ n)) atTop (𝓝 0))
    (φ : (n : ℕ) → (Fin n → Fin N) × (Fin n → Fin N) → ℂ)
    (hφ : ∀ n, EisertEntQIT.ModifiedREE.IsUnitVector (φ n))
    (hφA : ∀ n, EisertEntQIT.ModifiedREE.trA (EisertEntQIT.ModifiedREE.pureState (φ n)) = EisertEntQIT.ModifiedREE.trA (σ n))
    (hφB : ∀ n, EisertEntQIT.ModifiedREE.trB (EisertEntQIT.ModifiedREE.pureState (φ n)) = EisertEntQIT.ModifiedREE.trB (σ n))
    (hφψ : Tendsto (fun n => EisertEntQIT.Negativity.traceNorm (EisertEntQIT.ModifiedREE.pureState (φ n) - EisertEntQIT.ModifiedREE.pureState (vecPow n ψ))) atTop (𝓝 0))
    (hφσ : Tendsto (fun n => EisertEntQIT.Negativity.traceNorm (EisertEntQIT.ModifiedREE.pureState (φ n) - σ n)) atTop (𝓝 0)) :
    PerCopyVanishing (fun n => EisertEntQIT.ModifiedREE.modRelEnt (EisertEntQIT.ModifiedREE.pureState (φ n))) (fun n => EisertEntQIT.ModifiedREE.modRelEnt (σ n)) := by sorry

end EisertEntQIT.Asymptotic
