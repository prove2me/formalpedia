-- Prove2me | Theorems.hex_74.hex_cf.Thm_NoLowDegTest_theorem_5_1
-- name    : NoLowDegTest.theorem_5_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:52:04.4885+00:00
-- url     : https://prove2.me/theorems/74cf896d-912d-5fd8-b44a-4ff4363e7102
-- title:
--   Theorem 5.1 — random-coefficient weight-$t$ errors are correctable in $\mathrm{RM}_q[m,m(q-1)-(2d+2)]$ w.p. $\ge1-tq^{r-m}$
-- statement:
--   Let $q$ be prime, $m\ge1$, $0\le d\le\lfloor(m(q-1)-2)/2\rfloor$, $0\le r\le m$, and let $t\le D_{d,q}(r)$ be a positive integer. Let $e_t=\sum_{i=1}^tc_i\delta_{a_i}$ for independent uniformly random $c_i\in\mathbb F_q^\times$ and $a_i\in\mathbb F_q^m$. Then $\mathrm{RM}_q[m,m(q-1)-(2d+2)]$ can correct $e_t$ (it is the only word of Hamming weight $\le t$ in $e_t+\mathrm{RM}_q[m,m(q-1)-(2d+2)]$) with probability at least $1-tq^{r-m}$.
--
--   Differences from the source:
--   - reading: "RM_q[m, m(q−1) − (2d+2)] can correct e_t" → e_t is the only vector of weight ≤ t in its coset; reason: the notion used in the proof of Corollary 5.13 and in Corollary 5.14; it implies that e_t is the unique minimum-weight coset member
--   - encoding: d ≤ ⌊(m(q−1)−2)/2⌋ → 2d + 2 ≤ m(q−1); reason: equivalent for natural numbers, without truncated subtraction
--   - encoding: probability over independent uniform c_i ∈ F_q^× and a_i ∈ F_q^m → a count over (Fin t → (ZMod q)ˣ) × (Fin t → F_q^m) divided by (q−1)^t q^{mt}; reason: the uniform product law; collisions among the a_i are allowed as printed
-- source:
--   Alrabiah, Arunachalam, Grewal and Wright, arXiv:2608.00265v1, Theorem 5.1, p. 25

import Mathlib
import Definitions.hex_45.hex_90.Def_NoLowDegTest_ReedMuller
import Definitions.hex_52.hex_74.Def_TwoFoldOPI_Supplement_rmCount

set_option autoImplicit false

open Matrix ComplexOrder

namespace NoLowDegTest

open Classical in
/-- Theorem 5.1, arXiv:2608.00265v1, p. 25 (generalization of [ASW15, Theorem 6.2]): let `q` be
prime, `m ≥ 1`, `0 ≤ d ≤ ⌊(m(q−1)−2)/2⌋`, `0 ≤ r ≤ m`, `t ≤ D_{d,q}(r)` a positive integer, and
`e_t = ∑_{i=1}^t c_i δ_{a_i}` for uniformly random `c_i ∈ F_q^×` and `a_i ∈ F_q^m`. Then
`RM_q[m, m(q−1) − (2d+2)]` can correct `e_t` (it is the only word of weight `≤ t` in its coset) with
probability at least `1 − tq^{r−m}`. -/
theorem theorem_5_1 {m q : ℕ} [Fact q.Prime] (hm : 1 ≤ m) (d r t : ℕ)
    (hd : 2 * d + 2 ≤ m * (q - 1)) (hr : r ≤ m) (ht1 : 1 ≤ t)
    (ht : t ≤ TwoFoldOPI.Supplement.rmCount q r d) :
    1 - (t : ℝ) * (q : ℝ) ^ ((r : ℤ) - m) ≤
      ((Finset.univ.filter fun ca : (Fin t → (ZMod q)ˣ) × (Fin t → (Fin m → ZMod q)) =>
          ∀ e' : (Fin m → ZMod q) → ZMod q, wt e' ≤ t →
            e' - ∑ i, Pi.single (ca.2 i) ((ca.1 i : (ZMod q)ˣ) : ZMod q) ∈
              RM q m ((m : ℤ) * ((q : ℤ) - 1) - (2 * (d : ℤ) + 2)) →
            e' = ∑ i, Pi.single (ca.2 i) ((ca.1 i : (ZMod q)ˣ) : ZMod q)).card : ℝ) /
        (((q : ℝ) - 1) ^ t * (q : ℝ) ^ (m * t)) := by sorry

end NoLowDegTest
