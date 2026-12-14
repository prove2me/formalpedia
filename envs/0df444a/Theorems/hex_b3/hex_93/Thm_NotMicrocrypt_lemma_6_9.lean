-- Prove2me | Theorems.hex_b3.hex_93.Thm_NotMicrocrypt_lemma_6_9
-- name    : NotMicrocrypt.lemma_6_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:31:29.42802+00:00
-- url     : https://prove2.me/theorems/b39337f1-f5c7-5f20-82ec-ea494a3de908
-- title:
--   Lemma 6.9 (Moments of a Haar-state projection)
-- statement:
--   Let $|\vartheta\rangle$ be a Haar-random unit vector in $\mathbb C^N$, and let $\Pi$ be an orthogonal projector of rank $r$ with $1\le r\le N$. For every positive integer $m$,
--   $$\mathbb E_\vartheta\big[\|\Pi|\vartheta\rangle\|_2^{2m}\big]=\binom{r+m-1}m\Big/\binom{N+m-1}m=(r)_m/(N)_m,$$
--   where $(x)_m$ is the rising factorial.
--
--   Differences from the source:
--   - encoding: a Haar-random unit vector |ϑ⟩ in ℂ^N → U|e_0⟩ with U distributed by the normalized Haar measure haarU on U(N); reason: the unitarily invariant law on the sphere is the law of U|e_0⟩
-- source:
--   Gulati, Khurana, Tomer, How Not to Build Microcrypt, arXiv:2609.30253v1, Lemma 6.9, p. 31

import Mathlib
import Definitions.hex_6c.hex_4b.Def_NotMicrocrypt_Dist
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU

open scoped BigOperators Matrix ComplexOrder
open MeasureTheory QAdvFew.PoQOracle.Supplement

namespace NotMicrocrypt

/-- **Lemma 6.9 (Moments of a Haar-state projection)**, arXiv:2609.30253v1, p. 31. Let `|ϑ⟩` be a
Haar-random unit vector in `ℂ^N` (`|ϑ⟩ = U|e_0⟩`, `U` Haar-distributed on `U(N)`), and let `Π` be an
orthogonal projector of rank `r`, `1 ≤ r ≤ N`. For every positive integer `m`,
`E_ϑ[‖Π|ϑ⟩‖₂^{2m}] = C(r+m−1, m)/C(N+m−1, m) = (r)_m/(N)_m`, where
`(x)_m = Π_{j=0}^{m−1}(x + j)` is the rising factorial. -/
theorem lemma_6_9 (N r : ℕ) (hr : 1 ≤ r) (hrN : r ≤ N) (Pr : Matrix (Fin N) (Fin N) ℂ)
    (hPr : Pr.IsHermitian ∧ Pr * Pr = Pr) (hrank : Pr.rank = r) (m : ℕ) (hm : 1 ≤ m) :
    ∫ U : Matrix.unitaryGroup (Fin N) ℂ,
        norm2 (Pr *ᵥ (U.1 *ᵥ fun i => if i.val = 0 then 1 else 0)) ^ (2 * m) ∂(haarU (Fin N)) =
      ((Nat.choose (r + m - 1) m : ℕ) : ℝ) / ((Nat.choose (N + m - 1) m : ℕ) : ℝ) ∧
    ((Nat.choose (r + m - 1) m : ℕ) : ℝ) / ((Nat.choose (N + m - 1) m : ℕ) : ℝ) =
      risingFact r m / risingFact N m := by sorry

end NotMicrocrypt
