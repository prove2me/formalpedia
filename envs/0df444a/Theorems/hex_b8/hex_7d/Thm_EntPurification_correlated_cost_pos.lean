-- Prove2me | Theorems.hex_b8.hex_7d.Thm_EntPurification_correlated_cost_pos
-- name    : EntPurification.correlated_cost_pos
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:23:01.545564+00:00
-- url     : https://prove2.me/theorems/b87d7767-bdb9-5f02-a475-1f8236646369
-- title:
--   Sec. III.A: every correlated state has $E_{LOq}(\rho)>0$
-- statement:
--   For every bipartite density matrix $\rho$ that is correlated, i.e. $\rho_{AB}\ne\rho_A\otimes\rho_B$, $E_{LOq}(\rho)>0$.
--
--   Differences from the source:
--   - reading: Eq. (1): E_LOq(ρ) = lim_{ε→0} inf{m/n | ∃ L_LOq, D(L_LOq(|Ψ−⟩⟨Ψ−|^{⊗m}), ρ^{⊗n}) ≤ ε}, L_LOq using o(n) quantum communication → ELOq ρ = sup_{ε>0} R(ε), R(ε) = inf of rates R for which there are m_n, c_n ∈ ℕ with c_n/n → 0, limsup m_n/n ≤ R and, for all large n, an LOq protocol of cost ≤ c_n taking |Ψ−⟩⟨Ψ−|^{⊗m_n} (Alice holding the first qubit of each singlet) to within Bures distance ε of ρ^{⊗n}; reason: o(n) is a property of a sequence of protocols, so Eq. (1) is read as a rate over sequences; R(ε) is nonincreasing in ε, so the limit ε → 0 is the supremum over ε > 0
--   - reading: local operations (TCP maps on one party, ancillas allowed) assisted by m qubits of classical or quantum communication (pp. 1, 4, 7) → IsLOq m L: L is a finite composition of local Kraus-form channels of Alice or of Bob (any finite output) and transmissions of q-qubit registers in either direction, of total cost Σ q ≤ m; reason: the paper gives no formal protocol model; classical messages are sent as qubits ("we may as well call all communication quantum communication", p. 1); measurements with classical registers are TCP maps
--   - encoding: E_LOq(ρ) a nonnegative number → ELOq ρ : ℝ≥0∞ (⊤ if no rate is achievable); real quantities enter through ENNReal.ofReal; reason: every compared real quantity (Ep/n, Ic/n, Iq/2) is nonnegative, so ENNReal.ofReal is exact; the infimum of an empty set of rates is ⊤ rather than a junk 0
--   - encoding: finite-dimensional Hilbert spaces H_dA ⊗ H_dB, operators and vectors on them → finite index types A, B; operators Matrix (A × B) (A × B) ℂ (Kronecker order), vectors A × B → ℂ, density matrices WildeQIT.IsDensityOperator, channels Kraus-form WildeQIT.QChannel; reason: every finite-dimensional Hilbert space with a basis is ℂ^A; every TCP map has a Kraus form
-- source:
--   arXiv:quant-ph/0202044v3, Sec. III.A (E_LOq > 0 for every correlated state), p. 7

import Mathlib
import Definitions.hex_1b.hex_82.Def_EntPurification_Measures
import Definitions.hex_ef.hex_a6.Def_EntPurification_LOq

/-!
Terhal, Horodecki, Leung, DiVincenzo, *The entanglement of purification*,
arXiv:quant-ph/0202044v3, Sec. III.A, p. 7.
-/

open Matrix Filter Topology
open scoped Kronecker ComplexOrder ENNReal

namespace EntPurification

open WildeQIT

/-- **Sec. III.A** (p. 7; announced p. 2). The LOq entanglement cost of every correlated density
matrix (`ρ_{AB} ≠ ρ_A ⊗ ρ_B`) is nonzero: `E_LOq(ρ) > 0`. -/
theorem correlated_cost_pos {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : IsDensityOperator ρ)
    (hcorr : ρ ≠ margA ρ ⊗ₖ margB ρ) : 0 < ELOq ρ := by sorry

end EntPurification
