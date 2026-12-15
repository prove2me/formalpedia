-- Prove2me | Theorems.hex_85.hex_64.Thm_EisertEntQIT_ModifiedREE_proposition_2_7
-- name    : EisertEntQIT.ModifiedREE.proposition_2_7
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-08T13:08:59.55244+00:00
-- url     : https://prove2.me/theorems/8564f500-d057-52bc-88a8-b37d22e2d703
-- title:
--   Proposition 2.7 — $E_\mu$ is an entanglement monotone for every $\mu\in[0,1]$
-- statement:
--   On $\mathcal H=\mathbb C^N\otimes\mathbb C^N$, for every $\mu\in[0,1]$ the functional
--   $$E_\mu(\sigma)=\min_{\omega\in\mathcal D_\sigma(\mathcal H)}\ \min_{\rho\in\mathcal D_\sigma(\mathcal H)}S(\rho\|\mu\sigma+(1-\mu)\omega)\qquad(2.42)$$
--   is an entanglement monotone: it satisfies conditions (i)–(iii), with values in $[0,+\infty]$, and for $\mu<1$ it is finite (real-valued) on every state. For $\mu=1$, $E_1(\sigma)=\min_{\rho\in\mathcal D_\sigma(\mathcal H)}S(\rho\|\sigma)$ takes the value $+\infty$ on pure entangled states (p. 33), and the statement includes this case.
--
--   Differences from the source:
--   - encoding: S(σ‖ρ) = tr[σ(log₂σ − log₂ρ)], +∞ when supp σ ⊄ supp ρ → the published WildeQIT.QMemory.qRelEntropy σ ρ (base 2, EReal, ⊤ unless ker ρ ⊆ ker σ); reason: same functional on states; the +∞ convention is the one the book uses for E_1 (p. 33)
--   - encoding: min over ω, ρ ∈ D_σ(H) → infimum (⨅) in EReal; reason: the book's minima are attained (compact sets, lower semicontinuous S), so the minimum and the infimum coincide; the infimum of an empty set is +∞ and does not occur for states
--   - encoding: H = ℂ^N ⊗ ℂ^N, states S(H) → matrices indexed by Fin N × Fin N (Alice first), states = WildeQIT.IsDensityOperator (PSD, trace one); reason: Lean convention for finite-dimensional systems; same instances
--   - reading: condition (i): E : S(H) → ℝ → IsEntanglementMonotone (values in [0, +∞], EReal, 0 ≤ E σ on states) plus an explicit clause E_μ(σ) ≠ ⊤ for every state σ when μ < 1; reason: the book applies "entanglement monotone" to E_1, which "maps S(H) on ℝ ∪ {∞}" and "diverges on pure states" (p. 33, PDF 43), so the extended value is admitted only at μ = 1; for μ < 1 real-valuedness is kept as a clause
--   - reading: (iii) monotonicity when "one of the parties, say, Alice" performs a local generalized measurement → IsEntanglementMonotone requires (2.3) for local measurements of Alice (A ⊗ 1) and of Bob (1 ⊗ B); reason: condition (iii) concerns either party; the proofs end with "The same argument applies to the other party" (p. 28)
--   - encoding: local generalized measurement (2.2): outcomes i = 1..K, Kraus operators A_{i,j}, σ_i = ∑_j(A_{i,j}⊗1)σ(A_{i,j}⊗1)†/p_i → outcome set ι and inner index κ arbitrary finite types; postState is the zero matrix when p_i = 0 and enters with weight p_i = 0 (EReal: 0·(+∞) = 0); reason: a common inner index set is obtained by padding with zero operators; the p_i = 0 convention only fixes an undefined term of weight zero
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, Proposition 2.7, p. 30

import Mathlib
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_8f.hex_3c.Def_WildeQIT_QMemory_qRelEntropy
import Definitions.hex_5f.hex_dd.Def_EisertEntQIT_ModifiedREE_Basic
import Definitions.hex_51.hex_f4.Def_EisertEntQIT_ModifiedREE_Measures

namespace EisertEntQIT.ModifiedREE

/-- **Proposition 2.7** (Eisert, *Entanglement in Quantum Information Theory*,
arXiv:quant-ph/0610253v1, Proposition 2.7, p. 30, PDF 40): "`E_μ` is an entanglement monotone for
all `μ ∈ [0, 1]`."

On `H = ℂ^N ⊗ ℂ^N`, `E_μ(σ) = min_{ω ∈ D_σ(H)} min_{ρ ∈ D_σ(H)} S(ρ‖μσ + (1 − μ)ω)` (2.42)
satisfies conditions (i)–(iii) for every `μ ∈ [0, 1]`, with values in `[0, +∞]` (`E_1` is `+∞` on
pure entangled states, p. 33); for `μ < 1` it is real-valued (finite) on every state, as condition
(i)'s `E : S(H) → ℝ` requires (the book relaxes this for `E_1` only, p. 33). -/
theorem proposition_2_7 {N : ℕ} (μ : ℝ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    IsEntanglementMonotone (muRelEnt (a := Fin N) (b := Fin N) μ) ∧
      (μ < 1 → ∀ σ : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ, WildeQIT.IsDensityOperator σ →
        muRelEnt μ σ ≠ ⊤) := by sorry

end EisertEntQIT.ModifiedREE
