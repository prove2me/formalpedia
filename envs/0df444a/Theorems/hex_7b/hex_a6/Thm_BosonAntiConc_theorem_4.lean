-- Prove2me | Theorems.hex_7b.hex_a6.Thm_BosonAntiConc_theorem_4
-- name    : BosonAntiConc.theorem_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:39:09.14199+00:00
-- url     : https://prove2.me/theorems/7ba6e462-d595-51ea-8281-63c4bce48ed7
-- title:
--   Theorem 4 — recursive projection onto the irreducible components $\lambda_j^{(n)}$ (corrected: $\alpha_{r,j+1,n}$ also at $r=j$)
-- statement:
--   Let $m\ge2$ and $O\in W_n$. For every $0\le j\le n$, the component $O_j^{(n)}=P_j^{(n)}(O)$ of $O$ on the irreducible component $\lambda_j^{(n)}$ is given recursively by
--   $$O_j^{(n)}=\frac{1}{\alpha_{j,j+1,n}}\Big(R_{n\to j+1}\circ L_{j+1\to n}(O)-\sum_{r=0}^{j-1}\alpha_{r,j+1,n}\,O_r^{(n)}\Big),$$
--   where for $r\le j\le n$
--   $$\alpha_{r,j+1,n}=\frac{(n-r)!\,(m+n+r-1)!}{(j-r)!\,(j+m+r-1)!},\qquad\text{so}\qquad \alpha_{j,j+1,n}=\frac{(n-j)!\,(m+n+j-1)!}{(m+2j-1)!}.$$
--
--   This projects an operator onto the irreducible components without Clebsch–Gordan bases, and leads to the norm formula of Theorem 5.
--
--   **Formalization Note** $R_{n\to j+1}\circ L_{j+1\to n}$ is `raiseLower m n j`; `alpha m n r j` is $\alpha_{r,j+1,n}$.
--
--   Differences from the source:
--   - correction: α_{r,j+1,n} defined 'for all r < j ⩽ n' (C7), but (C6) uses α_{j,j+1,n} → α_{r,j+1,n} by the same formula for r ≤ j; reason: boundary convention: at r = j the formula gives (n−j)!(m+n+j−1)!/(m+2j−1)!, the value stated in Theorem 5 and Eq. (E37)
--   - generalization: O an observable acting on the n-photon sector → every O ∈ W_n (not necessarily Hermitian); reason: both sides are linear in O and Hermitian operators span W_n over ℂ, so the identity for observables gives it for all O
--   - encoding: m modes (the decomposition of [23] and d_k^(n) need m ≥ 2) → hypothesis 2 ≤ m; reason: d_k^(n) is undefined at m = 1 and λ_k^(n) is named through it
-- source:
--   H. Mhiri, H. Thomas, L. Monbroussou, U. Chabaud, Z. Holmes, E. Kashefi, Boson sampling beyond the dilute regime: second moments and anti-concentration, arXiv:2604.14323v1, Section C 2, Theorem 4, p. 31 (Eqs. (C6)–(C7)); proof pp. 31–33 (Eq. (C32))

import Mathlib
import Definitions.hex_4f.hex_b9.Def_BosonAntiConc_RepBasics
import Definitions.hex_62.hex_0b.Def_BosonAntiConc_Fock
import Definitions.hex_56.hex_17.Def_BosonAntiConc_Photonic
import Definitions.hex_62.hex_c4.Def_BosonAntiConc_Irreps
import Definitions.hex_ef.hex_04.Def_BosonAntiConc_Special
open Matrix MeasureTheory Filter Topology Asymptotics

namespace BosonAntiConc

/-- **Theorem 4** (arXiv:2604.14323v1, Theorem 4, p. 31). Let `m ≥ 2` and `O ∈ W_n`. For every
`0 ≤ j ≤ n`, the component `O_j^(n) = P_j^(n)(O)` of `O` on the irreducible component `λ_j^(n)` is
given recursively by
`O_j^(n) = (1/α_{j,j+1,n}) (R_{n→j+1} ∘ L_{j+1→n}(O) − Σ_{r=0}^{j−1} α_{r,j+1,n} O_r^(n))`, where
`α_{r,j+1,n} = (n−r)!(m+n+r−1)! / ((j−r)!(j+m+r−1)!)` for `r ≤ j ≤ n`. -/
theorem theorem_4 (m n j : ℕ) (hm : 2 ≤ m) (hj : j ≤ n) (O : Op m n) :
    proj m n j O =
      ((alpha m n j j : ℝ) : ℂ)⁻¹ •
        (raiseLower m n j O -
          ∑ r ∈ Finset.range j, ((alpha m n r j : ℝ) : ℂ) • proj m n r O) := by sorry

end BosonAntiConc
