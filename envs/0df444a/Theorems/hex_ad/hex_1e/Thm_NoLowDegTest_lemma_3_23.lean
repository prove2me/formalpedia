-- Prove2me | Theorems.hex_ad.hex_1e.Thm_NoLowDegTest_lemma_3_23
-- name    : NoLowDegTest.lemma_3_23
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:55:19.155135+00:00
-- url     : https://prove2.me/theorems/ad1e1039-8809-56bf-ac2d-6c304c44ca79
-- title:
--   Lemma 3.23 — block bounds $q^{t-m}$ and $(q+1)q^{t-m}$
-- statement:
--   Let $q$ be prime, $m\ge1$ and $t\in\mathbb N$. Then $\|\Pi_{=t}(\rho_0-\rho_1)\Pi_{=t}\|_1\le q^{t-m}$ and $\|\Pi_{<t}(\rho_0-\rho_1)\Pi_{<t}\|_1\le(q+1)\,q^{t-m}$.
--
--   Differences from the source:
--   - encoding: m unrestricted (ρ1 samples v ≠ 0^m) → m ≥ 1; reason: ρ1 is defined only for m ≥ 1
-- source:
--   Alrabiah, Arunachalam, Grewal and Wright, arXiv:2608.00265v1, Lemma 3.23, p. 20

import Mathlib
import Definitions.hex_97.hex_e8.Def_NoLowDegTest_Basic
import Definitions.hex_08.hex_c0.Def_NoLowDegTest_Degree2

set_option autoImplicit false

open Matrix ComplexOrder

namespace NoLowDegTest

/-- Lemma 3.23, arXiv:2608.00265v1, p. 20: `‖Π_{=t}(ρ0 − ρ1)Π_{=t}‖₁ ≤ q^{t−m}` and
`‖Π_{<t}(ρ0 − ρ1)Π_{<t}‖₁ ≤ (q + 1)·q^{t−m}`. -/
theorem lemma_3_23 (m q t : ℕ) [Fact q.Prime] (hm : 1 ≤ m) :
    traceNorm (PiEq m q t * (rho0 m q t - rho1 m q t) * PiEq m q t) ≤ (q : ℝ) ^ ((t : ℤ) - m) ∧
      traceNorm (PiLt m q t * (rho0 m q t - rho1 m q t) * PiLt m q t) ≤
        ((q : ℝ) + 1) * (q : ℝ) ^ ((t : ℤ) - m) := by sorry

end NoLowDegTest
