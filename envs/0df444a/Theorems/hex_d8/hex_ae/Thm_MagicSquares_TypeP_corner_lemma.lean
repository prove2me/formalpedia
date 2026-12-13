-- Prove2me | Theorems.hex_d8.hex_ae.Thm_MagicSquares_TypeP_corner_lemma
-- name    : MagicSquares.TypeP.corner_lemma
-- status  : Proved
-- author  : @Yuxuan Xu
-- created : 2026-12-13T13:39:27.393589+00:00
-- url     : https://prove2.me/theorems/d8aeef4f-e27c-529f-8e25-ae116cd6832e
-- title:
--   Lemma 2.1 — corner relation for constant $p\times p$ block sums
-- statement:
--   Let $A$ be an $(mp+1)\times(qp+1)$ integer array, with $p>0$. Suppose every block of entries beginning at $(i,j)$, where $i+p\le mp+1$ and $j+p\le qp+1$, has the same sum $C$. Then the four outside corners satisfy $A_{00}+A_{mp,qp}=A_{0,qp}+A_{mp,0}$. This is Lemma 2.1 in full generality, including rectangular arrays.
-- source:
--   John Lorch, *Linear Type-p Most-Perfect Squares*, arXiv:1712.09600v1 (2017), Lemma 2.1, pp. 2--3, https://arxiv.org/abs/1712.09600v1

import Definitions.hex_fa.hex_2a.Def_LorchTypeP

namespace MagicSquares
namespace TypeP

variable {n p : ℕ}

open Finset
theorem corner_lemma {m nn C : ℕ} (hp : 0 < p) (A : ℕ → ℕ → ℕ)
    (h : ∀ i j : ℕ, i + p ≤ m * p + 1 → j + p ≤ nn * p + 1 →
      ∑ a ∈ range p, ∑ b ∈ range p, A (i + a) (j + b) = C) :
    A 0 0 + A (m * p) (nn * p) = A 0 (nn * p) + A (m * p) 0 := by sorry

end TypeP
end MagicSquares
