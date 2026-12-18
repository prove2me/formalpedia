-- Prove2me | Theorems.hex_7a.hex_c4.Thm_FullNonlocality_result_4
-- name    : FullNonlocality.result_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:15:17.068522+00:00
-- url     : https://prove2.me/theorems/7ac4e494-54f7-5160-8763-bd11a69dcfeb
-- title:
--   Result 4 — under arbitrary POVMs $\mathrm{LC}\ge[(\sqrt{\lambda_0}-\sqrt{\lambda_1}(d^2-1))/d^2]^2>0$ when $\lambda_0>\lambda_1(d^2-1)^2$
-- statement:
--   Let $|\psi\rangle=\sum_{i=0}^{d-1}\sqrt{\lambda_i}|ii\rangle$ be a $d$-dimensional entangled state ($d\ge2$, $\lambda_1>0$) with $\lambda_0\ge\lambda_1\ge\dots\ge\lambda_{d-1}$ and $\lambda_0>\lambda_1(d^2-1)^2$, and let $c=\big[(\sqrt{\lambda_0}-\sqrt{\lambda_1}(d^2-1))/d^2\big]^2$. Then $c>0$, and the local content is at least $c$ under arbitrary local measurements: for every finite Bell scenario (any numbers of inputs and outcomes) and all POVMs $\{A_{a|x}\}_a$ of Alice and $\{B_{b|y}\}_b$ of Bob on $\mathbb C^d$, the distribution $p_Q(a,b|x,y)=\operatorname{Tr}[(A_{a|x}\otimes B_{b|y})|\psi\rangle\langle\psi|]$ has $\mathrm{LC}(p_Q)\ge c$. In particular the state has nonzero local content and is not fully nonlocal.
--
--   Differences from the source:
--   - encoding: "local content LC of a state" (the smallest local content over local measurements, p. 7) is at least c → c ≤ LC(p_Q) for the distribution of every finite scenario with POVMs; reason: a lower bound on an infimum is a lower bound on every member
--   - reading: "has a nonzero local content LC at least c" → 0 < c ∧ c ≤ LC(p_Q) for every such p_Q; reason: both clauses of the conclusion
--   - reading: "d-dimensional entangled state" with λ_0 ≥ λ_1 ≥ ⋯ → d ≥ 2, λ antitone Schmidt coefficients and 0 < λ_1; reason: sorted Schmidt coefficients give an entangled state iff λ_1 > 0
-- source:
--   Renner, Lobo, Konderak, Augusiak, Acín, arXiv:2604.26605v1, Result 4, p. 8

import Mathlib
import Definitions.hex_81.hex_76.Def_FullNonlocality_QuantumBehaviour
import Definitions.hex_f6.hex_58.Def_FullNonlocality_Schmidt

set_option autoImplicit false

namespace FullNonlocality

/-- Result 4 (arXiv:2604.26605v1, Eq. (36), p. 8): a `d`-dimensional entangled state
`|ψ⟩ = ∑_{i<d} √λ_i |ii⟩` with `λ_0 ≥ λ_1 ≥ ⋯ ≥ λ_{d−1}` and `λ_0 > λ_1 (d² − 1)²` has nonzero
local content, at least `[(√λ_0 − √λ_1 (d² − 1))/d²]²`, under arbitrary local POVMs: the bound is
positive and holds for the distribution of every finite Bell scenario with POVMs (any number of
outcomes, any ranks). -/
theorem result_4 (d : ℕ) (hd : 2 ≤ d) (lam : Fin d → ℝ) (hlam : IsSchmidtCoeffs lam)
    (hanti : Antitone lam) (hent : 0 < lam ⟨1, by omega⟩)
    (hgap : lam ⟨1, by omega⟩ * ((d : ℝ) ^ 2 - 1) ^ 2 < lam ⟨0, by omega⟩) :
    0 < ((Real.sqrt (lam ⟨0, by omega⟩) - Real.sqrt (lam ⟨1, by omega⟩) * ((d : ℝ) ^ 2 - 1)) /
        (d : ℝ) ^ 2) ^ 2 ∧
    ∀ (n n' mA mB : ℕ) (A : Fin n → Fin mA → Matrix (Fin d) (Fin d) ℂ)
      (B : Fin n' → Fin mB → Matrix (Fin d) (Fin d) ℂ),
      (∀ x, IsPOVM (A x)) → (∀ y, IsPOVM (B y)) →
      ((Real.sqrt (lam ⟨0, by omega⟩) - Real.sqrt (lam ⟨1, by omega⟩) * ((d : ℝ) ^ 2 - 1)) /
          (d : ℝ) ^ 2) ^ 2 ≤
        localContent (quantumBehaviour (pureState (schmidtVec lam)) A B) := by sorry

end FullNonlocality
