-- Prove2me | Theorems.hex_af.hex_df.Thm_FullNonlocality_maxent_fnl_d_ge_4
-- name    : FullNonlocality.maxent_fnl_d_ge_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:40:12.540316+00:00
-- url     : https://prove2.me/theorems/afdf5571-bd5c-576b-b644-880a05bf7d24
-- title:
--   Sec. V — every maximally entangled state of $\mathbb C^d\otimes\mathbb C^d$, $d\ge4$, is fully nonlocal
-- statement:
--   Let $d\ge4$ and let $\psi\in\mathbb C^d\otimes\mathbb C^d$ be maximally entangled, i.e. its reduced state on Alice's side is $\mathbb 1/d$: $\sum_j\psi(i,j)\overline{\psi(i',j)}=\delta_{ii'}/d$ for all $i,i'$ (for instance $\psi=\sum_{i<d}\frac1{\sqrt d}|ii\rangle$, the Schmidt form with $\lambda_i=1/d$). Then $|\psi\rangle\langle\psi|$ is fully nonlocal.
--
--   Differences from the source:
--   - reading: "all maximally entangled states in dimension d ≥ 4", derived for the Schmidt form λ_i = 1/d → every vector of ℂ^d ⊗ ℂ^d whose reduced state is 1/d (the definition of maximal entanglement); this includes ∑_i |ii⟩/√d; reason: the sentence is about all maximally entangled states; each is a local-unitary image of the Schmidt form, which the Lean also covers
-- source:
--   Renner, Lobo, Konderak, Augusiak, Acín, arXiv:2604.26605v1, Sec. V maximally entangled states, d ≥ 4 (Eq. (22)), p. 5

import Mathlib
import Definitions.hex_81.hex_76.Def_FullNonlocality_QuantumBehaviour
import Definitions.hex_f6.hex_58.Def_FullNonlocality_Schmidt

set_option autoImplicit false

namespace FullNonlocality

/-- Sec. V (arXiv:2604.26605v1, Eq. (22), p. 5): every maximally entangled state of
`ℂ^d ⊗ ℂ^d` with `d ≥ 4` is fully nonlocal. A vector `ψ` is maximally entangled when its reduced
state on Alice's side is `1/d` times the identity, `∑_j ψ(i, j) conj ψ(i', j) = δ_{i i'}/d`
(this includes the Schmidt form `∑_i (1/√d) |ii⟩`, i.e. `λ_i = 1/d`). -/
theorem maxent_fnl_d_ge_4 (d : ℕ) (hd : 4 ≤ d) (ψ : Fin d × Fin d → ℂ)
    (hψ : ∀ i i', ∑ j, ψ (i, j) * star (ψ (i', j)) = if i = i' then 1 / (d : ℂ) else 0) :
    IsFullyNonlocalState (pureState ψ) := by sorry

end FullNonlocality
