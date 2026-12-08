-- Prove2me | Theorems.hex_ce.hex_8b.Thm_NoLowDegTest_corollary_5_14
-- name    : NoLowDegTest.corollary_5_14
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:52:16.945662+00:00
-- url     : https://prove2.me/theorems/ce8b151d-db87-5882-af97-33cf2f79f975
-- title:
--   Corollary 5.14 — w.p. $\ge1-tq^{r-m}$, $e_t$ is the unique weight-$\le t$ pattern with its syndrome
-- statement:
--   Let $q$ be prime, $m\ge1$, $0\le d\le\lfloor(m(q-1)-2)/2\rfloor$, $0\le r\le m$, $t\le D_{d,q}(r)$ and $e_t\sim\mathcal E^t_{q^m,q}$. Let $H$ be a parity-check matrix of $\mathrm{RM}_q[m,m(q-1)-(2d+2)]$. Then with probability at least $1-tq^{r-m}$ the error pattern $e_t$ is the unique error pattern of weight at most $t$ having syndrome $He_t$.
--
--   Differences from the source:
--   - encoding: "same syndrome under a parity-check matrix H of the code" → e′ − e_t ∈ RM_q[m, m(q−1) − (2d+2)]; reason: ker H is the code, so the same syndrome is the same coset and no H is chosen
--   - encoding: d ≤ ⌊(m(q−1)−2)/2⌋ → 2d + 2 ≤ m(q−1); reason: equivalent for natural numbers
--   - encoding: probability over e_t ∼ E^t_{q^m,q} → #{a ∈ (F_q^m)^t : …} / q^{mt} with e_t = δ_{a_1} + ⋯ + δ_{a_t}; reason: Definition 2.4
-- source:
--   Alrabiah, Arunachalam, Grewal and Wright, arXiv:2608.00265v1, Corollary 5.14, p. 30

import Mathlib
import Definitions.hex_97.hex_e8.Def_NoLowDegTest_Basic
import Definitions.hex_45.hex_90.Def_NoLowDegTest_ReedMuller
import Definitions.hex_52.hex_74.Def_TwoFoldOPI_Supplement_rmCount

set_option autoImplicit false

open Matrix ComplexOrder

namespace NoLowDegTest

open Classical in
/-- Corollary 5.14, arXiv:2608.00265v1, p. 30: let `q` be prime, `m ≥ 1`,
`0 ≤ d ≤ ⌊(m(q−1)−2)/2⌋`, `0 ≤ r ≤ m`, `t ≤ D_{d,q}(r)` and `e_t ∼ E^t_{q^m,q}`. With `H` a
parity-check matrix of `RM_q[m, m(q−1) − (2d+2)]`, with probability at least `1 − tq^{r−m}` the error
pattern `e_t` is the unique error pattern of weight at most `t` having syndrome `He_t` (same syndrome
= same coset of the code). -/
theorem corollary_5_14 {m q : ℕ} [Fact q.Prime] (hm : 1 ≤ m) (d r t : ℕ)
    (hd : 2 * d + 2 ≤ m * (q - 1)) (hr : r ≤ m) (ht : t ≤ TwoFoldOPI.Supplement.rmCount q r d) :
    1 - (t : ℝ) * (q : ℝ) ^ ((r : ℤ) - m) ≤
      ((Finset.univ.filter fun a : Fin t → (Fin m → ZMod q) =>
          ∀ e' : (Fin m → ZMod q) → ZMod q, wt e' ≤ t →
            e' - (errVec a : (Fin m → ZMod q) → ZMod q) ∈
              RM q m ((m : ℤ) * ((q : ℤ) - 1) - (2 * (d : ℤ) + 2)) →
            e' = errVec a).card : ℝ) / (q : ℝ) ^ (m * t) := by sorry

end NoLowDegTest
