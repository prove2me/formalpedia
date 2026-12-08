-- Prove2me | Theorems.hex_4d.hex_4e.Thm_ShirokovInputDim_eq_14
-- name    : ShirokovInputDim.eq_14
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:30:27.431813+00:00
-- url     : https://prove2.me/theorems/4d4ed8a7-edd7-5ec7-9e1b-d641c76c3939
-- title:
--   Eq. (14) — $\chi(\{p_i,\rho_i\})=I(A:B)_{\hat\omega}$ for the qc-state $\hat\omega=\sum_ip_i\rho_i\otimes|i\rangle\langle i|$
-- statement:
--   Let $\{p_i,\rho_i\}_{i=1}^m$ be an ensemble of $m\le+\infty$ states of a separable system $A$, and let $\{|i\rangle\}$ be an orthonormal basis of $H_B$. Then the Holevo quantity $\chi(\{p_i,\rho_i\})=\sum_ip_iH(\rho_i\,\|\,\bar\rho)$ equals the mutual information $I(A:B)_{\hat\omega}$ of the qc-state $\hat\omega_{AB}=\sum_ip_i\rho_i\otimes|i\rangle\langle i|$. Both sides lie in $[0,+\infty]$.
--
--   Differences from the source:
--   - encoding: separable (finite- or infinite-dimensional) Hilbert spaces H, states S(H), trace norm, completed tensor products, channels (CPTP maps T(H_A) → T(H_B)) → ℓ²(I) for a countable basis-label type I (product labels for tensor products), coefficient arrays, the published nuclear trace class, states and CPTP channels (Dependency50.P33, Frontier18.P01); reason: every separable Hilbert space has a countable orthonormal basis; the same objects and values; footnote 1's infinite-dimensional systems are included, finite ones as well
--   - encoding: an ensemble of m ≤ +∞ states and an orthonormal basis {|i⟩}_{i=1}^m of an m-dimensional H_B → ℕ-labelled ensembles (finite ones padded with zero weights) and the standard basis of H_B = ℓ²(ℕ); reason: the padded qc-state is the image of the m-dimensional one under an isometric embedding of H_B, which leaves the mutual information unchanged; zero weights add nothing to χ
--   - encoding: log of unspecified base → natural logarithm (Real.log), entropies in nats; reason: every term of every bound scales by the same factor under a change of base
-- source:
--   M. E. Shirokov, Continuity bounds for information characteristics of quantum channels depending on input dimension, arXiv:1604.00568v1, Eq. (14), p. 5

import Mathlib
import Definitions.hex_17.hex_43.Def_QAlgorithms_Papers_Independent_Frontier18_P01
import Definitions.hex_19.hex_fb.Def_QAlgorithms_Papers_Independent_Renew46_P08

open scoped ENNReal

namespace ShirokovInputDim

open QAlgorithms.Papers.Independent.Frontier18.P01 (CountableStateEnsemble)
open QAlgorithms.Papers.Independent.Renew46.P08 (countableHolevo qmi qcState)

/-- Eq. (14) (arXiv:1604.00568v1, p. 5). For every finite or countable ensemble `{pᵢ, ρᵢ}` of
states of a separable system `A` (labels `ℕ`, finite ensembles padded by zero weights), the
Holevo quantity `χ({pᵢ, ρᵢ}) = Σᵢ pᵢ H(ρᵢ ‖ ρ̄)` equals the quantum mutual information
`I(A:B)_ω̂` of the qc-state `ω̂_{AB} = Σᵢ pᵢ ρᵢ ⊗ |i⟩⟨i|`, `{|i⟩}` the standard basis of
`H_B = ℓ²(ℕ)`; both sides in `[0, +∞]`. -/
theorem eq_14 {A : Type} [Countable A] (e : CountableStateEnsemble A) :
    countableHolevo e = qmi (qcState e) := by sorry

end ShirokovInputDim
