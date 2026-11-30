-- Prove2me | Theorems.hex_d3.hex_a8.Thm_TestingEstimation_Dense_FF_mcdiarmid_uniform
-- name    : TestingEstimation.Dense.FF.mcdiarmid_uniform
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:49:32.61913+00:00
-- url     : https://prove2.me/theorems/d3a844c7-8f59-4183-a167-11e323c329ba
-- title:
--   McDiarmid's inequality for uniform finite product samples
-- statement:
--   Let $X$ be a finite nonempty set and $N\ge 0$. Let $x=(x_1,\dots,x_N)$ be uniform on $X^N$ (independent uniform coordinates), and let $f:X^N\to\mathbb R$ have bounded differences: changing one coordinate changes $f$ by at most $c$, i.e. $|f(x)-f(x^{(i\to a)})|\le c$ for all $x$, $i$, $a$. Then for every $t>0$,
--
--   $$\Pr\big[f(x)-\mathbb E f\ge t\big]\le \exp\Big(-\frac{2t^2}{Nc^2}\Big),\qquad \Pr\big[\mathbb E f-f(x)\ge t\big]\le \exp\Big(-\frac{2t^2}{Nc^2}\Big).$$
--
--   Probabilities and expectations are uniform averages over $X^N$.
--
--   This is the finite uniform special case of McDiarmid's bounded-differences inequality; it is the exponential concentration tool behind the union bounds in the subsampling theorem.
--
--   **Formalization Note** Probabilities are written as `mean` of a $0/1$ indicator over `Fin N → X`. When $Nc^2=0$ Lean's division gives $\exp(0)=1$, so the bound is trivial there.
-- source:
--   McDiarmid 1989; used in BCCFM arXiv:2608.00203, Lemma 4.2 (p. 9); finite uniform form

import Definitions.hex_0a.hex_66.Def_TestingEstimation_Dense_CSP

namespace TestingEstimation.Dense.FF

theorem mcdiarmid_uniform {X : Type} [Fintype X] [Nonempty X] (N : ℕ)
    (f : (Fin N → X) → ℝ) (c : ℝ)
    (hc : ∀ (x : Fin N → X) (i : Fin N) (a : X), |f x - f (Function.update x i a)| ≤ c)
    (t : ℝ) (ht : 0 < t) :
    mean (fun x => if t ≤ f x - mean f then (1:ℝ) else 0) ≤
        Real.exp (-2 * t ^ 2 / ((N:ℝ) * c ^ 2)) ∧
    mean (fun x => if t ≤ mean f - f x then (1:ℝ) else 0) ≤
        Real.exp (-2 * t ^ 2 / ((N:ℝ) * c ^ 2)) := by sorry

end TestingEstimation.Dense.FF
