-- Prove2me | Theorems.hex_5c.hex_9e.Thm_FullNonlocality_lemma_appD_overlap
-- name    : FullNonlocality.lemma_appD_overlap
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:39:09.18923+00:00
-- url     : https://prove2.me/theorems/5c9e5a0a-85ba-5465-a3de-31cf5000a106
-- title:
--   Lemma (Appendix D) — overlaps of Bob's MUB post-measurement vectors: $\le\sqrt{\lambda_{\max}}$, resp. $\le\min_j f(\lambda_j)\le1-(d-\sqrt d)\lambda_{\min}$
-- statement:
--   Let $\lambda$ be Schmidt coefficients on $\mathbb C^d$ and let $|A_{a|x}\rangle$, $x\in[n]$ ($n\ge1$), be $n$ mutually unbiased bases of $\mathbb C^d$ whose first basis is the Schmidt (computational) basis, $|A_{a|1}\rangle=|a\rangle$ (Eq. (D1)). Let $|\psi^B_{a|x}\rangle$ be Bob's post-measurement vectors (D2): $|a\rangle$ for $x=1$ and $\sum_j\sqrt{\lambda_j}\,e^{-i\phi^j_{a|x}}|j\rangle$ with $e^{-i\phi^j_{a|x}}=\sqrt d\,\overline{\langle j|A_{a|x}\rangle}$ for $x\ne1$. Then for all settings $x'>x$ and outcomes $a,a'$ (Eq. (D3)):
--   $$|\langle\psi^B_{a|x}|\psi^B_{a'|x'}\rangle|\le\sqrt{\lambda_{\max}}\quad\text{if }x=1,$$
--   $$|\langle\psi^B_{a|x}|\psi^B_{a'|x'}\rangle|\le\min_{\lambda\in\{\lambda_j\}_j}f(\lambda)\le1-(d-\sqrt d)\lambda_{\min}\quad\text{if }x\ne1,$$
--   where $f(\lambda)=\sum_j|\lambda_j-\lambda|+\lambda\sqrt d$.
--
--   Differences from the source:
--   - encoding: settings x ∈ [n] with x = 1 the Schmidt basis; the phases e^{iφ^j_{a|x}} of (D1) → Fin n with index 0 the Schmidt basis (hypothesis e 0 a = standard basis vector); e^{−iφ^j_{a|x}} = √d · conj ⟨j|A_{a|x}⟩ as on p. 13; reason: 0-based indexing; every MUB family whose first basis is the computational one has the form (D1) with these phases
--   - encoding: min_{λ ∈ {λ_j}_j} f(λ), λ_max, λ_min → ⨅ j, f(λ_j), ⨆ i, λ_i, ⨅ i, λ_i over Fin d; reason: finite nonempty index (d ≥ 1 since ∑ λ = 1), so these are the minimum and maximum
-- source:
--   Renner, Lobo, Konderak, Augusiak, Acín, arXiv:2604.26605v1, Lemma (Appendix D), p. 12

import Mathlib
import Definitions.hex_65.hex_a5.Def_FullNonlocality_IsMUBFamily
import Definitions.hex_f6.hex_58.Def_FullNonlocality_Schmidt
import Definitions.hex_87.hex_2f.Def_FullNonlocality_MUBPostMeas

set_option autoImplicit false

open Matrix

namespace FullNonlocality

/-- Lemma (Appendix D) (arXiv:2604.26605v1, Eq. (D3), p. 12): when Alice measures
`|ψ⟩ = ∑_i √λ_i |ii⟩` along `n` mutually unbiased bases whose first is the Schmidt basis, Bob's
post-measurement vectors (D2) satisfy, for `x' > x`,
`|⟨ψ^B_{a|x}|ψ^B_{a'|x'}⟩| ≤ √λ_max` if `x` is the first setting, and otherwise
`|⟨ψ^B_{a|x}|ψ^B_{a'|x'}⟩| ≤ min_{λ ∈ {λ_j}} f(λ) ≤ 1 − (d − √d) λ_min`. -/
theorem lemma_appD_overlap (n d : ℕ) (hn : 1 ≤ n) (lam : Fin d → ℝ) (hlam : IsSchmidtCoeffs lam)
    (e : Fin n → Fin d → Fin d → ℂ) (he : IsMUBFamily e)
    (he0 : ∀ a, e ⟨0, hn⟩ a = Pi.single a 1) :
    ∀ x x' : Fin n, x < x' → ∀ a a' : Fin d,
      (x.val = 0 →
        ‖star (postMeasVecD lam e x a) ⬝ᵥ postMeasVecD lam e x' a'‖ ≤ Real.sqrt (lamMax lam)) ∧
      (x.val ≠ 0 →
        ‖star (postMeasVecD lam e x a) ⬝ᵥ postMeasVecD lam e x' a'‖ ≤
            ⨅ j, overlapFun lam (lam j) ∧
          ⨅ j, overlapFun lam (lam j) ≤ 1 - ((d : ℝ) - Real.sqrt d) * lamMin lam) := by sorry

end FullNonlocality
