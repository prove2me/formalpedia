-- Prove2me | Theorems.hex_c4.hex_52.Thm_PhotonicLXEB_lemma_2
-- name    : PhotonicLXEB.lemma_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:15:32.571482+00:00
-- url     : https://prove2.me/theorems/c452c943-3739-5705-89a2-696d8652a177
-- title:
--   Lemma 2: $\operatorname{Tr}[\mathbb P_{2r}\mathbb D_{m,n}]$ in closed form
-- statement:
--   For $m\ge1$ and $0\le r\le\lfloor n/2\rfloor$,
--   $$\operatorname{Tr}[\mathbb P_{2r}\mathbb D_{m,n}]=\frac{2n-4r+1}{2n-2r+1}\,\frac{\binom{n-r}r}{\binom{2n-2r}n}\,\frac{(m+n)_{n-2r}(\frac{m-1}2)_r}{(\frac{m+1}2)_{n-r}}.$$
--
--   Differences from the source:
--   - encoding: traces of operators on Sym^n(ℂ^m)^{⊗2} → Matrix.trace on (ℂ^m)^{⊗2n} of operators that vanish off Sym^n ⊗ Sym^n; reason: the operators are supported on the subspace, so the traces agree
-- source:
--   arXiv:2604.15258v2, Lemma 2, p. 11

import Mathlib
import Definitions.hex_ed.hex_58.Def_PhotonicLXEB_youngProj
import Definitions.hex_68.hex_da.Def_PhotonicLXEB_Dmn
import Definitions.hex_43.hex_86.Def_PhotonicLXEB_poch

open Matrix

namespace PhotonicLXEB

/-- **Lemma 2**, Kolarovszki, Kaposi, Zimborás, Oszmaniec, arXiv:2604.15258v2, Lemma 2,
Eq. (33), p. 11 (restated p. 32). For `0 ≤ r ≤ ⌊n/2⌋`,
`Tr[P_{2r} D_{m,n}] = (2n − 4r + 1)/(2n − 2r + 1) · C(n − r, r)/C(2n − 2r, n) ·`
`(m + n)_{n−2r} ((m−1)/2)_r / ((m+1)/2)_{n−r}`. -/
theorem lemma_2 (m n r : ℕ) (hm : 1 ≤ m) (hr : r ≤ n / 2) :
    (youngProj m n (2 * r) * Dmn m n).trace =
      (((2 * (n : ℝ) - 4 * r + 1) / (2 * (n : ℝ) - 2 * r + 1) *
          ((Nat.choose (n - r) r : ℝ) / (Nat.choose (2 * n - 2 * r) n : ℝ)) *
          (poch ((m : ℝ) + n) (n - 2 * r) * poch (((m : ℝ) - 1) / 2) r /
            poch (((m : ℝ) + 1) / 2) (n - r)) : ℝ) : ℂ) := by sorry

end PhotonicLXEB
