-- Prove2me | Theorems.hex_b5.hex_14.Thm_FullNonlocality_result_3
-- name    : FullNonlocality.result_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:47:14.393138+00:00
-- url     : https://prove2.me/theorems/b514c154-cc9b-5f90-ac01-2592260376c6
-- title:
--   Result 3 — under projective measurements $\mathrm{LC}\ge[(\sqrt{\lambda_0}-\sqrt{\lambda_1}(d-1))/d]^2>0$ when $\lambda_0>\lambda_1(d-1)^2$
-- statement:
--   Let $|\psi\rangle=\sum_{i=0}^{d-1}\sqrt{\lambda_i}|ii\rangle$ be a $d$-dimensional entangled state ($d\ge2$, $\lambda_1>0$) with $\lambda_0\ge\lambda_1\ge\dots\ge\lambda_{d-1}$ and $\lambda_0>\lambda_1(d-1)^2$, and let $c=\big[(\sqrt{\lambda_0}-\sqrt{\lambda_1}(d-1))/d\big]^2$. Then $c>0$, and if Alice and Bob perform projective measurements the local content is at least $c$: for every finite Bell scenario (any numbers of inputs and outcomes) and all projective measurements $\{A_{a|x}\}_a$ of Alice and $\{B_{b|y}\}_b$ of Bob on $\mathbb C^d$ (projectors of any rank), the distribution $p_Q(a,b|x,y)=\operatorname{Tr}[(A_{a|x}\otimes B_{b|y})|\psi\rangle\langle\psi|]$ has $\mathrm{LC}(p_Q)\ge c$. In particular the local content of the state under projective measurements is nonzero.
--
--   Differences from the source:
--   - encoding: "local content LC of a state" (the smallest local content over local measurements, p. 7) is at least c → c ≤ LC(p_Q) for the distribution of every finite scenario with projective measurements; reason: a lower bound on an infimum is a lower bound on every member
--   - reading: "has a nonzero local content LC at least c" → 0 < c ∧ c ≤ LC(p_Q) for every such p_Q; reason: both clauses of the conclusion; nonzero follows from LC ≥ c > 0
--   - reading: "d-dimensional entangled state" with λ_0 ≥ λ_1 ≥ ⋯ → d ≥ 2, λ antitone Schmidt coefficients and 0 < λ_1; reason: sorted Schmidt coefficients give an entangled state iff λ_1 > 0
-- source:
--   Renner, Lobo, Konderak, Augusiak, Acín, arXiv:2604.26605v1, Result 3, p. 7

import Mathlib
import Definitions.hex_81.hex_76.Def_FullNonlocality_QuantumBehaviour
import Definitions.hex_f6.hex_58.Def_FullNonlocality_Schmidt

set_option autoImplicit false

namespace FullNonlocality

/-- Result 3 (arXiv:2604.26605v1, Eq. (34), p. 7): a `d`-dimensional entangled state
`|ψ⟩ = ∑_{i<d} √λ_i |ii⟩` with `λ_0 ≥ λ_1 ≥ ⋯ ≥ λ_{d−1}` and `λ_0 > λ_1 (d − 1)²` has nonzero
local content, at least `[(√λ_0 − √λ_1 (d − 1))/d]²`, if Alice and Bob perform projective
measurements: the bound is positive and holds for the distribution of every finite Bell scenario
with projective measurements (any number of outcomes, any ranks). -/
theorem result_3 (d : ℕ) (hd : 2 ≤ d) (lam : Fin d → ℝ) (hlam : IsSchmidtCoeffs lam)
    (hanti : Antitone lam) (hent : 0 < lam ⟨1, by omega⟩)
    (hgap : lam ⟨1, by omega⟩ * ((d : ℝ) - 1) ^ 2 < lam ⟨0, by omega⟩) :
    0 < ((Real.sqrt (lam ⟨0, by omega⟩) - Real.sqrt (lam ⟨1, by omega⟩) * ((d : ℝ) - 1)) / d) ^ 2 ∧
    ∀ (n n' mA mB : ℕ) (A : Fin n → Fin mA → Matrix (Fin d) (Fin d) ℂ)
      (B : Fin n' → Fin mB → Matrix (Fin d) (Fin d) ℂ),
      (∀ x, IsProjectiveMeas (A x)) → (∀ y, IsProjectiveMeas (B y)) →
      ((Real.sqrt (lam ⟨0, by omega⟩) - Real.sqrt (lam ⟨1, by omega⟩) * ((d : ℝ) - 1)) / d) ^ 2 ≤
        localContent (quantumBehaviour (pureState (schmidtVec lam)) A B) := by sorry

end FullNonlocality
