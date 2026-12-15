-- Prove2me | Theorems.hex_9f.hex_1d.Thm_PhotonicLXEB_proposition_9
-- name    : PhotonicLXEB.proposition_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:15:05.177259+00:00
-- url     : https://prove2.me/theorems/9f1da4fe-9dad-504e-8495-177c16858943
-- title:
--   Proposition 9: $\operatorname{Tr}[\mathbb S_q\mathbb D_{m,n}]$ in closed form
-- statement:
--   For $m\ge1$ and $0\le q\le n$,
--   $$\operatorname{Tr}[\mathbb S_q\mathbb D_{m,n}]=\frac1{\binom nq}\,\frac{(\frac{m+1}2)_n}{(\frac{m+1}2)_q(\frac{m+1}2)_{n-q}}.$$
--
--   Differences from the source:
--   - encoding: traces of operators on Sym^n(ℂ^m)^{⊗2} → Matrix.trace on (ℂ^m)^{⊗2n} of operators that vanish off Sym^n ⊗ Sym^n; reason: the operators are supported on the subspace, so the traces agree
-- source:
--   arXiv:2604.15258v2, Proposition 9, p. 30

import Mathlib
import Definitions.hex_68.hex_da.Def_PhotonicLXEB_Dmn
import Definitions.hex_43.hex_86.Def_PhotonicLXEB_poch

open Matrix

namespace PhotonicLXEB

/-- **Proposition 9**, Kolarovszki, Kaposi, Zimborás, Oszmaniec, arXiv:2604.15258v2,
Proposition 9, Eq. (B4), p. 30. For `0 ≤ q ≤ n`,
`Tr[S_q D_{m,n}] = (1/C(n, q)) · ((m+1)/2)_n / (((m+1)/2)_q ((m+1)/2)_{n−q})`,
with `D_{m,n} = E_{n∼U_{m,n}}|n⟩⟨n|^{⊗2}` (Eq. (32)) and rising Pochhammer symbols (Eq. (16)). -/
theorem proposition_9 (m n q : ℕ) (hm : 1 ≤ m) (hq : q ≤ n) :
    (bswap m n q * Dmn m n).trace =
      (((1 / (Nat.choose n q : ℝ)) * poch (((m : ℝ) + 1) / 2) n /
        (poch (((m : ℝ) + 1) / 2) q * poch (((m : ℝ) + 1) / 2) (n - q)) : ℝ) : ℂ) := by sorry

end PhotonicLXEB
