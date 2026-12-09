-- Prove2me | Theorems.hex_92.hex_b8.Thm_BeyondKappaQLS_corollary_2
-- name    : BeyondKappaQLS.corollary_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:28:08.084349+00:00
-- url     : https://prove2.me/theorems/92b8ab25-cd79-5bc8-9391-9aceed6fdff0
-- title:
--   Corollary 2 (generalized inverse of a finite step function)
-- statement:
--   Let $x_1<x_2<\dots<x_n$ be real numbers with weights $w_k>0$ and $f(s)=\sum_{x_k\le s}w_k$. Then (37) for every $s$,
--   $$f(s-)=\sum_{x_k<s}w_k,\qquad f(s+)=f(s)=\sum_{x_k\le s}w_k.$$
--   Moreover (38), for every $0<y<\sum_{k=1}^nw_k$, $f^+(y)$ is a real number $q$ with $f(q-)\le y<f(q)$: a $y$-quantile whose right inequality is strict.
--
--   Differences from the source:
--   - encoding: x_1 < x_2 < … < x_n → x : Fin n → ℝ strictly monotone; reason: the same data
--   - encoding: f⁺(y) is a y-quantile with f(f⁺(y)−) ≤ y < f(f⁺(y)) → ∃ q : ℝ, f⁺(y) = q in EReal, leftLim f q ≤ y and y < f q; reason: finiteness of f⁺(y) is implicit in the paper's formula; f(q+) = f(q) by (37), so q is a y-quantile
-- source:
--   Dalzell, Li and Su, arXiv:2607.07691v2, Corollary 2, p. 18

import Mathlib
import Definitions.hex_a2.hex_7c.Def_BeyondKappaQLS_GenInverse

set_option autoImplicit false

namespace BeyondKappaQLS

/-- **Corollary 2** (arXiv:2607.07691v2, p. 18). Let `x_1 < x_2 < ⋯ < x_n` be real numbers with
weights `w_k > 0` and `f(s) = Σ_{x_k ≤ s} w_k`. Then (37) `f(s−) = Σ_{x_k < s} w_k` and
`f(s+) = f(s) = Σ_{x_k ≤ s} w_k` for every `s`; and (38) for every `0 < y < Σ_k w_k`,
`f⁺(y)` is a real number `q` with `f(q−) ≤ y < f(q)`. -/
theorem corollary_2 (n : ℕ) (x : Fin n → ℝ) (hx : StrictMono x) (w : Fin n → ℝ)
    (hw : ∀ k, 0 < w k) :
    let f : ℝ → ℝ := fun s => ∑ k ∈ Finset.univ.filter (fun k => x k ≤ s), w k
    (∀ s : ℝ, Function.leftLim f s = ∑ k ∈ Finset.univ.filter (fun k => x k < s), w k ∧
      Function.rightLim f s = f s) ∧
    ∀ y : ℝ, 0 < y → y < ∑ k, w k →
      ∃ q : ℝ, genInv f y = (q : EReal) ∧ Function.leftLim f q ≤ y ∧ y < f q := by sorry

end BeyondKappaQLS
