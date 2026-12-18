-- Prove2me | Theorems.hex_97.hex_37.Thm_FullNonlocality_theorem_3
-- name    : FullNonlocality.theorem_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:40:24.490936+00:00
-- url     : https://prove2.me/theorems/9737b003-c8aa-542f-9325-d271354d2cb9
-- title:
--   Theorem 3 — MUB criterion: $\sum\sqrt{\lambda_i}|ii\rangle$ is fully nonlocal under (26), in particular under (27)
-- statement:
--   Suppose there are at least $n\ge2$ mutually unbiased bases in a Hilbert space of dimension $d$, and let $\lambda$ be Schmidt coefficients on $\mathbb C^d$. Then the state $|\psi\rangle_{AB}=\sum_{i=0}^{d-1}\sqrt{\lambda_i}\,|ii\rangle$ is fully nonlocal if
--   $$\frac2n\lambda_{\max}+\frac{n-2}n\Big[1-(d-\sqrt d)\lambda_{\min}\Big]^2\le\frac{n-2}{2n-2}.\qquad(26)$$
--   In particular, it is fully nonlocal if
--   $$\max\Big(\sqrt{\lambda_{\max}},\,1-(d-\sqrt d)\lambda_{\min}\Big)\le\sqrt{\frac{n-2}{2n-2}}.\qquad(27)$$
--
--   Differences from the source:
--   - encoding: "at least n MUBs" with n unrestricted in the statement → n ≥ 2; reason: at n = 1 the right sides (n − 2)/(2n − 2) = −1/0 are undefined; Lean's x/0 = 0 would turn (26) into 2λ_max ≤ (1 − (d − √d)λ_min)², which λ = (1/2, 1/2, 0) in d = 3 satisfies although the embedded two-qubit maximally entangled state is fully nonlocal only with infinitely many settings (pp. 3, 5, [29]); for n = 2 both hypotheses are unsatisfiable, so n ≥ 2 excludes only the undefined case
--   - encoding: λ_max, λ_min → ⨆ i, λ_i and ⨅ i, λ_i over Fin d; reason: finite nonempty index, so maximum and minimum
-- source:
--   Renner, Lobo, Konderak, Augusiak, Acín, arXiv:2604.26605v1, Theorem 3, p. 6

import Mathlib
import Definitions.hex_81.hex_76.Def_FullNonlocality_QuantumBehaviour
import Definitions.hex_65.hex_a5.Def_FullNonlocality_IsMUBFamily
import Definitions.hex_f6.hex_58.Def_FullNonlocality_Schmidt

set_option autoImplicit false

namespace FullNonlocality

/-- Theorem 3 (arXiv:2604.26605v1, Eqs. (26)-(27), p. 6): if there are at least `n ≥ 2` mutually
unbiased bases in dimension `d`, the state `|ψ⟩_AB = ∑_{i<d} √λ_i |ii⟩` is fully nonlocal if
`(2/n) λ_max + ((n − 2)/n) [1 − (d − √d) λ_min]² ≤ (n − 2)/(2n − 2)` (26); in particular if
`max(√λ_max, 1 − (d − √d) λ_min) ≤ √((n − 2)/(2n − 2))` (27). -/
theorem theorem_3 (d n : ℕ) (hn : 2 ≤ n)
    (hMUB : ∃ e : Fin n → Fin d → Fin d → ℂ, IsMUBFamily e)
    (lam : Fin d → ℝ) (hlam : IsSchmidtCoeffs lam) :
    (2 / (n : ℝ) * lamMax lam +
          ((n : ℝ) - 2) / n * (1 - ((d : ℝ) - Real.sqrt d) * lamMin lam) ^ 2 ≤
        ((n : ℝ) - 2) / (2 * n - 2) →
      IsFullyNonlocalState (pureState (schmidtVec lam))) ∧
    (max (Real.sqrt (lamMax lam)) (1 - ((d : ℝ) - Real.sqrt d) * lamMin lam) ≤
        Real.sqrt (((n : ℝ) - 2) / (2 * n - 2)) →
      IsFullyNonlocalState (pureState (schmidtVec lam))) := by sorry

end FullNonlocality
