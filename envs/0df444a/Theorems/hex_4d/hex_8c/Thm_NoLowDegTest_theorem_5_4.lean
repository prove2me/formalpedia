-- Prove2me | Theorems.hex_4d.hex_8c.Thm_NoLowDegTest_theorem_5_4
-- name    : NoLowDegTest.theorem_5_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:50:09.545239+00:00
-- url     : https://prove2.me/theorems/4d8c9b7c-1fd5-5d18-b28b-11106b2535cf
-- title:
--   Theorem 5.4 — $t\le D_{d,q}(r)$ random evaluation functionals are independent w.p. $\ge1-tq^{r-m}$
-- statement:
--   Let $q$ be prime, $m\ge1$, $0\le d\le m(q-1)$ and $0\le r\le m$. Let $v_1,\dots,v_t$ be independent uniformly random points of $\mathbb F_q^m$. If $t\le D_{d,q}(r)$, then
--   $$\Pr[E_{v_1},\dots,E_{v_t}\text{ are linearly independent}]\ge1-tq^{r-m}.$$
--
--   Differences from the source:
--   - encoding: Pr over independent uniform v_1, …, v_t → #{v ∈ (F_q^m)^t : (E_{v_1}, …, E_{v_t}) linearly independent} / q^{mt}; reason: the uniform law on (F_q^m)^t; linear independence of the indexed family, so a repeated point counts as dependent
-- source:
--   Alrabiah, Arunachalam, Grewal and Wright, arXiv:2608.00265v1, Theorem 5.4, p. 25

import Mathlib
import Definitions.hex_45.hex_90.Def_NoLowDegTest_ReedMuller
import Definitions.hex_52.hex_74.Def_TwoFoldOPI_Supplement_rmCount

set_option autoImplicit false

open Matrix ComplexOrder

namespace NoLowDegTest

open Classical in
/-- Theorem 5.4, arXiv:2608.00265v1, p. 25 (generalization of [ASW15, Theorem 4.5]): let `q` be
prime, `m ≥ 1`, `0 ≤ d ≤ m(q−1)`, `0 ≤ r ≤ m`, and let `v_1, …, v_t` be independent uniformly random
points of `F_q^m`. If `t ≤ D_{d,q}(r)`, then `Pr[E_{v_1}, …, E_{v_t} are linearly independent] ≥ 1 − tq^{r−m}`. -/
theorem theorem_5_4 {m q : ℕ} [Fact q.Prime] (hm : 1 ≤ m) (d r t : ℕ) (hd : d ≤ m * (q - 1))
    (hr : r ≤ m) (ht : t ≤ TwoFoldOPI.Supplement.rmCount q r d) :
    1 - (t : ℝ) * (q : ℝ) ^ ((r : ℤ) - m) ≤
      ((Finset.univ.filter fun v : Fin t → (Fin m → ZMod q) =>
          LinearIndependent (ZMod q) (fun i => evalE m q d (v i))).card : ℝ) /
        (q : ℝ) ^ (m * t) := by sorry

end NoLowDegTest
