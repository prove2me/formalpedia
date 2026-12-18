-- Prove2me | Theorems.hex_a0.hex_3b.Thm_MixedTomoReduction_proposition_2_6
-- name    : MixedTomoReduction.proposition_2_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:39:36.166418+00:00
-- url     : https://prove2.me/theorems/a03bd0d7-de98-5eb7-b46f-85519ee2d192
-- title:
--   Symmetric subspace projector recurrence
-- statement:
--   Let $n\ge2$ and $1\le m\le n$. Then
--   $$\Pi^{n,d}_{\mathrm{sym}}=\Big(\frac{e+X_n}{n}\Big)\cdots\Big(\frac{e+X_{m+1}}{m+1}\Big)\cdot\Pi^{m,d}_{\mathrm{sym}}\otimes(I_d)^{\otimes(n-m)},$$
--   where the group-algebra element on the left acts on $(\mathbb C^d)^{\otimes n}$ through the permutation operators.
--
--   The recurrence expresses integrals of $|u\rangle\langle u|^{\otimes(n+k)}$ through Jucys–Murphy elements (Lemma 5.4).
--
--   Differences from the source:
--   - encoding: n ≥ 2 and 1 ≤ m ≤ n → n = m + k with 1 ≤ m and 2 ≤ m + k; reason: the register count n − m is the type index k; the same instances
-- source:
--   Pelecanos, Spilecki, Tang, Wright, Mixed state tomography reduces to pure state tomography, arXiv:2511.15806v1, p. 17, Proposition 2.6

import Mathlib
import Definitions.hex_a6.hex_cd.Def_MixedTomoReduction_Tensor

open Matrix MeasureTheory MixedCloning.Optimal
open scoped Matrix ComplexConjugate ComplexOrder

namespace MixedTomoReduction

/-- Proposition 2.6 (p. 17), with `n = m + k`: for `n ≥ 2` and `1 ≤ m ≤ n`,
`Π^{n,d}_sym = ((e + Xₙ)/n) ⋯ ((e + X_{m+1})/(m+1)) · Π^{m,d}_sym ⊗ I_d^{⊗(n−m)}`.
Pelecanos, Spilecki, Tang, Wright, arXiv:2511.15806v1. -/
theorem proposition_2_6 (d m k : ℕ) (hm : 1 ≤ m) (hn : 2 ≤ m + k) :
    symProjector (Fin d) (m + k) =
      permAction (jmUpperScaled m k) *
        tensorAppend (symProjector (Fin d) m) (1 : Op (Word (Fin d) k)) := by sorry

end MixedTomoReduction
