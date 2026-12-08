-- Prove2me | Theorems.hex_af.hex_b6.Thm_EntPurification_example_2
-- name    : EntPurification.example_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:22:02.749407+00:00
-- url     : https://prove2.me/theorems/afb63bb4-2463-5e35-8c58-c7a324a6eb98
-- title:
--   Example 2: $E_{LOq}=1$ and $I_c=1$ for the equal mixture of $|00\rangle\pm|11\rangle$
-- statement:
--   Let $\rho$ be the equal mixture of $|\Psi_0\rangle=\frac1{\sqrt2}(|00\rangle+|11\rangle)$ and $|\Psi_1\rangle=\frac1{\sqrt2}(|00\rangle-|11\rangle)$. Then $I_c(\rho)=1$ and $E_{LOq}(\rho)=1$.
--
--   Differences from the source:
--   - reading: Eq. (1): E_LOq(ρ) = lim_{ε→0} inf{m/n | ∃ L_LOq, D(L_LOq(|Ψ−⟩⟨Ψ−|^{⊗m}), ρ^{⊗n}) ≤ ε}, L_LOq using o(n) quantum communication → ELOq ρ = sup_{ε>0} R(ε), R(ε) = inf of rates R for which there are m_n, c_n ∈ ℕ with c_n/n → 0, limsup m_n/n ≤ R and, for all large n, an LOq protocol of cost ≤ c_n taking |Ψ−⟩⟨Ψ−|^{⊗m_n} (Alice holding the first qubit of each singlet) to within Bures distance ε of ρ^{⊗n}; reason: o(n) is a property of a sequence of protocols, so Eq. (1) is read as a rate over sequences; R(ε) is nonincreasing in ε, so the limit ε → 0 is the supremum over ε > 0
--   - reading: local operations (TCP maps on one party, ancillas allowed) assisted by m qubits of classical or quantum communication (pp. 1, 4, 7) → IsLOq m L: L is a finite composition of local Kraus-form channels of Alice or of Bob (any finite output) and transmissions of q-qubit registers in either direction, of total cost Σ q ≤ m; reason: the paper gives no formal protocol model; classical messages are sent as qubits ("we may as well call all communication quantum communication", p. 1); measurements with classical registers are TCP maps
--   - encoding: E_LOq(ρ) a nonnegative number → ELOq ρ : ℝ≥0∞ (⊤ if no rate is achievable); real quantities enter through ENNReal.ofReal; reason: every compared real quantity (Ep/n, Ic/n, Iq/2) is nonnegative, so ENNReal.ofReal is exact; the infimum of an empty set of rates is ⊤ rather than a junk 0
--   - encoding: max over local measurements M_A, M_B (Eq. (21)) → Ic: sSup over POVMs with finite outcome sets Fin k, Fin l; reason: the set of values is nonempty and bounded above (by Iq); max vs sup is the attainment question, not used
--   - encoding: log, S, H, η (base unspecified; bits by the paper's normalization: an EPR pair has Ep = 1) → Real.logb 2, published vnEntropy and binaryEntropy in bits; reason: the paper's values (Ep = 1 on Bell states, Ic = k for k EPR pairs, C₁ = 1 − H) fix base 2
-- source:
--   arXiv:quant-ph/0202044v3, Example 2, p. 8

import Mathlib
import Definitions.hex_1b.hex_82.Def_EntPurification_Measures
import Definitions.hex_ef.hex_a6.Def_EntPurification_LOq

/-!
Terhal, Horodecki, Leung, DiVincenzo, *The entanglement of purification*,
arXiv:quant-ph/0202044v3, Example 2, p. 8.
-/

open Matrix Filter Topology
open scoped Kronecker ComplexOrder ENNReal

namespace EntPurification

open WildeQIT

/-- **Example 2** (p. 8). For the equal mixture `ρ` of `|Ψ₀⟩ = (|00⟩ + |11⟩)/√2` and
`|Ψ₁⟩ = (|00⟩ − |11⟩)/√2`: `Ic(ρ) = 1` and `E_LOq(ρ) = 1`. -/
theorem example_2 : Ic example2State = 1 ∧ ELOq example2State = 1 := by sorry

end EntPurification
