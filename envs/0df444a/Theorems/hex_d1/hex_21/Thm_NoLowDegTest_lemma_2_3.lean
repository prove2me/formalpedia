-- Prove2me | Theorems.hex_d1.hex_21.Thm_NoLowDegTest_lemma_2_3
-- name    : NoLowDegTest.lemma_2_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:44:12.629579+00:00
-- url     : https://prove2.me/theorems/d121e7a7-8fd3-5366-a754-fcff5b2208e8
-- title:
--   Lemma 2.3 — $\nu(\mathcal D)\le\sqrt{1-\sum_x\mathcal D(x)^2}$
-- statement:
--   For every probability distribution $\mathcal D$ on a finite set $X$ ($\mathcal D\ge0$, $\sum_x\mathcal D(x)=1$),
--   $$\nu(\mathcal D)=\tfrac12\big\||\sqrt{\mathcal D}\rangle\langle\sqrt{\mathcal D}|-\mathrm{diag}(\mathcal D)\big\|_1\le\sqrt{1-\sum_{x\in X}\mathcal D(x)^2}.$$
--
--   Differences from the source: none.
-- source:
--   Alrabiah, Arunachalam, Grewal and Wright, arXiv:2608.00265v1, Lemma 2.3, p. 8

import Mathlib
import Definitions.hex_97.hex_e8.Def_NoLowDegTest_Basic

set_option autoImplicit false

open Matrix ComplexOrder

namespace NoLowDegTest

/-- Lemma 2.3, arXiv:2608.00265v1, p. 8: for any distribution `D` over a finite set `X`,
`ν(D) ≤ √(1 − ∑_x D(x)²)`. -/
theorem lemma_2_3 {X : Type*} [Fintype X] [DecidableEq X] (D : X → ℝ) (hD0 : ∀ x, 0 ≤ D x)
    (hD1 : ∑ x, D x = 1) :
    nu D ≤ Real.sqrt (1 - ∑ x, D x ^ 2) := by sorry

end NoLowDegTest
