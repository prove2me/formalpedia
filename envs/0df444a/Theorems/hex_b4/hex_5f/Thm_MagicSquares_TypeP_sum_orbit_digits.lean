-- Prove2me | Theorems.hex_b4.hex_5f.Thm_MagicSquares_TypeP_sum_orbit_digits
-- name    : MagicSquares.TypeP.sum_orbit_digits
-- status  : Open
-- author  : @Yuxuan Xu
-- created : 2026-12-13T13:40:38.977032+00:00
-- url     : https://prove2.me/theorems/b45f8534-7b3c-5760-8e2f-5256653b2a52
-- title:
--   Equation (4) — total symbols in a nonzero componentwise orbit
-- statement:
--   Let $d$ be a vector of length $2r$ with every coordinate nonzero over $\mathbb Z_p$, where $p$ is prime and $r\ge2$. For an arbitrary natural number $\nu$, the integers encoded by the digit vectors $(\nu_k+jd_k)_{k<2r}$ for $0\le j<p$ sum to $p(p^{2r}-1)/2$. The theorem is about their integer reassembly, not a sum in $\mathbb Z_p$.
-- source:
--   John Lorch, *Linear Type-p Most-Perfect Squares*, arXiv:1712.09600v1 (2017), equation (4), p. 8, https://arxiv.org/abs/1712.09600v1

import Definitions.hex_5a.hex_1b.Def_LorchLinear

namespace MagicSquares
namespace TypeP

variable {p r : ℕ} [Fact p.Prime]

open Finset
theorem sum_orbit_digits (hr : 2 ≤ r) (d : Fin (2 * r) → ZMod p)
    (hd : ∀ k, d k ≠ 0) (ν : ℕ) :
    2 * (∑ j ∈ range p,
      symVal (2 * r) (fun k => digitVec (2 * r) ν k + (j : ZMod p) * d k)) =
      p * (p ^ (2 * r) - 1) := by sorry

end TypeP
end MagicSquares
