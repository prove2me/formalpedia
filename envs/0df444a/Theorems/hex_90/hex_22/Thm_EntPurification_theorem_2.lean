-- Prove2me | Theorems.hex_90.hex_22.Thm_EntPurification_theorem_2
-- name    : EntPurification.theorem_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:22:24.672019+00:00
-- url     : https://prove2.me/theorems/90223b7d-aa8e-574e-9ced-503e1448f010
-- title:
--   Theorem 2: $E_{LOq}(\rho)=E_p^\infty(\rho)$
-- statement:
--   For every bipartite density matrix $\rho$ on $H_{d_A}\otimes H_{d_B}$, the sequence $E_p(\rho^{\otimes n})/n$ converges, and its limit $E_p^\infty(\rho)$ equals the entanglement cost $E_{LOq}(\rho)$ of creating $\rho$ from singlets by local operations with $o(n)$ communication.
--
--   Differences from the source:
--   - generalization: ρ on H_d ⊗ H_d → ρ on A × B for arbitrary finite types A, B (d_A ≠ d_B allowed); reason: specializes to the paper's statement at card A = card B = d; the proof does not use d_A = d_B
--   - encoding: E_LOq(ρ) = E_p^∞(ρ) with E_p^∞(ρ) = lim_n Ep(ρ^{⊗n})/n (Eq. (3)) → Tendsto (fun n => ENNReal.ofReal (Ep (tensorPow ρ n) / n)) atTop (𝓝 (ELOq ρ)); reason: asserts both that the limit exists and that it equals E_LOq(ρ); Ep ≥ 0, so ENNReal.ofReal is exact
--   - reading: Eq. (1): E_LOq(ρ) = lim_{ε→0} inf{m/n | ∃ L_LOq, D(L_LOq(|Ψ−⟩⟨Ψ−|^{⊗m}), ρ^{⊗n}) ≤ ε}, L_LOq using o(n) quantum communication → ELOq ρ = sup_{ε>0} R(ε), R(ε) = inf of rates R for which there are m_n, c_n ∈ ℕ with c_n/n → 0, limsup m_n/n ≤ R and, for all large n, an LOq protocol of cost ≤ c_n taking |Ψ−⟩⟨Ψ−|^{⊗m_n} (Alice holding the first qubit of each singlet) to within Bures distance ε of ρ^{⊗n}; reason: o(n) is a property of a sequence of protocols, so Eq. (1) is read as a rate over sequences; R(ε) is nonincreasing in ε, so the limit ε → 0 is the supremum over ε > 0
--   - reading: local operations (TCP maps on one party, ancillas allowed) assisted by m qubits of classical or quantum communication (pp. 1, 4, 7) → IsLOq m L: L is a finite composition of local Kraus-form channels of Alice or of Bob (any finite output) and transmissions of q-qubit registers in either direction, of total cost Σ q ≤ m; reason: the paper gives no formal protocol model; classical messages are sent as qubits ("we may as well call all communication quantum communication", p. 1); measurements with classical registers are TCP maps
--   - encoding: E_LOq(ρ) a nonnegative number → ELOq ρ : ℝ≥0∞ (⊤ if no rate is achievable); real quantities enter through ENNReal.ofReal; reason: every compared real quantity (Ep/n, Ic/n, Iq/2) is nonnegative, so ENNReal.ofReal is exact; the infimum of an empty set of rates is ⊤ rather than a junk 0
--   - encoding: Ep(ρ) = min over purifications ψ ∈ H_{AA′} ⊗ H_{BB′} of E(ψ) (Eq. (4)) → Ep ρ = sInf over all a, b : ℕ and unit vectors ψ on (A × Fin a) × (B × Fin b) with Tr_{A′B′}|ψ⟩⟨ψ| = ρ of S(Tr_{AA′}|ψ⟩⟨ψ|); reason: every finite purifying system is Fin a up to relabelling, which does not change the entropy; attainment of the minimum is the separate Lemma 1; the set is nonempty for a density matrix and bounded below by 0
--   - encoding: ρ^{⊗n} on (H_A ⊗ H_B)^{⊗n}, Alice holding all A factors → tensorPow ρ n on (Fin n → A) × (Fin n → B), entries ∏ᵢ ρ_{(xᵢ,yᵢ),(x′ᵢ,y′ᵢ)}; reason: the standing grouping of Alice's copies (Eqs. (1)-(3)); a reordering of tensor factors
--   - encoding: finite-dimensional Hilbert spaces H_dA ⊗ H_dB, operators and vectors on them → finite index types A, B; operators Matrix (A × B) (A × B) ℂ (Kronecker order), vectors A × B → ℂ, density matrices WildeQIT.IsDensityOperator, channels Kraus-form WildeQIT.QChannel; reason: every finite-dimensional Hilbert space with a basis is ℂ^A; every TCP map has a Kraus form
--   - encoding: log, S, H, η (base unspecified; bits by the paper's normalization: an EPR pair has Ep = 1) → Real.logb 2, published vnEntropy and binaryEntropy in bits; reason: the paper's values (Ep = 1 on Bell states, Ic = k for k EPR pairs, C₁ = 1 − H) fix base 2
-- source:
--   arXiv:quant-ph/0202044v3, Theorem 2, p. 5

import Mathlib
import Definitions.hex_1b.hex_82.Def_EntPurification_Measures
import Definitions.hex_ef.hex_a6.Def_EntPurification_LOq

/-!
Terhal, Horodecki, Leung, DiVincenzo, *The entanglement of purification*,
arXiv:quant-ph/0202044v3, Theorem 2, p. 5.
-/

open Matrix Filter Topology
open scoped Kronecker ComplexOrder ENNReal

namespace EntPurification

open WildeQIT

/-- **Theorem 2** (p. 5). The entanglement cost of `ρ` without (more than `o(n)`) communication
equals the regularized entanglement of purification: `Ep(ρ^{⊗n})/n` converges and its limit
`E_p^∞(ρ)` equals `E_LOq(ρ)`. -/
theorem theorem_2 {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : IsDensityOperator ρ) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (Ep (tensorPow ρ n) / n)) atTop (𝓝 (ELOq ρ)) := by sorry

end EntPurification
