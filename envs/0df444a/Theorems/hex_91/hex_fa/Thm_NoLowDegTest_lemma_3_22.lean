-- Prove2me | Theorems.hex_91.hex_fa.Thm_NoLowDegTest_lemma_3_22
-- name    : NoLowDegTest.lemma_3_22
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:54:54.865784+00:00
-- url     : https://prove2.me/theorems/91fae518-aedd-5eb2-90b1-f922b7392b65
-- title:
--   Lemma 3.22 — $\|\rho_0-\rho_1\|_1$ splits over the full-rank and rank-deficient blocks
-- statement:
--   Let $q$ be prime, $m\ge1$ and $t\in\mathbb N$. Then $\|\rho_0-\rho_1\|_1=\|\Pi_{=t}(\rho_0-\rho_1)\Pi_{=t}\|_1+\|\Pi_{<t}(\rho_0-\rho_1)\Pi_{<t}\|_1$.
--
--   Differences from the source:
--   - encoding: m unrestricted (ρ1 samples v ≠ 0^m) → m ≥ 1; reason: ρ1 is defined only for m ≥ 1
-- source:
--   Alrabiah, Arunachalam, Grewal and Wright, arXiv:2608.00265v1, Lemma 3.22, p. 20

import Mathlib
import Definitions.hex_97.hex_e8.Def_NoLowDegTest_Basic
import Definitions.hex_08.hex_c0.Def_NoLowDegTest_Degree2

set_option autoImplicit false

open Matrix ComplexOrder

namespace NoLowDegTest

/-- Lemma 3.22, arXiv:2608.00265v1, p. 20: `‖ρ0 − ρ1‖₁ = ‖Π_{=t}(ρ0 − ρ1)Π_{=t}‖₁ +
‖Π_{<t}(ρ0 − ρ1)Π_{<t}‖₁`. -/
theorem lemma_3_22 (m q t : ℕ) [Fact q.Prime] (hm : 1 ≤ m) :
    traceNorm (rho0 m q t - rho1 m q t) =
      traceNorm (PiEq m q t * (rho0 m q t - rho1 m q t) * PiEq m q t) +
        traceNorm (PiLt m q t * (rho0 m q t - rho1 m q t) * PiLt m q t) := by sorry

end NoLowDegTest
