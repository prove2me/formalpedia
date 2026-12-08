-- Prove2me | Theorems.hex_78.hex_59.Thm_NoLowDegTest_fact_3_10
-- name    : NoLowDegTest.fact_3_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:49:25.83881+00:00
-- url     : https://prove2.me/theorems/785928f8-b10e-5709-8524-d442d06d9236
-- title:
--   Fact 3.10 — Haar coordinates: $|\alpha_i|^2\sim\mathrm{Beta}(1,n-1)$
-- statement:
--   Let $|\psi\rangle=\sum_{i=1}^n\alpha_i|i\rangle$ be a Haar-random pure state of $\mathbb C^n$, $n\ge2$. For every $i$, $|\alpha_i|^2\sim\mathrm{Beta}(1,n-1)$: its law is the measure with density $(n-1)(1-x)^{n-2}$ on $[0,1]$.
--
--   Differences from the source:
--   - encoding: n arbitrary → n ≥ 2; reason: Beta(1, 0) is undefined; at n = 1, |α_1|² = 1 almost surely
--   - encoding: |α_i|² ∼ Beta(1, n−1) → the pushforward of the Haar measure under ψ ↦ |ψ_i|² equals Lebesgue measure on [0, 1] with density (n−1)(1−x)^{n−2}; reason: the Beta(1, n−1) density
-- source:
--   Alrabiah, Arunachalam, Grewal and Wright, arXiv:2608.00265v1, Fact 3.10, p. 14

import Mathlib
import Definitions.hex_97.hex_e8.Def_NoLowDegTest_Basic
import Definitions.hex_66.hex_1e.Def_NoLowDegTest_Haar

set_option autoImplicit false

open Matrix ComplexOrder MeasureTheory

namespace NoLowDegTest

/-- Fact 3.10, arXiv:2608.00265v1, p. 14: for a Haar-random pure state `|ψ⟩ = ∑_i α_i|i⟩` of `ℂ^n`
and every `i`, `|α_i|² ∼ Beta(1, n − 1)`, i.e. its law has density `(n−1)(1−x)^{n−2}` on `[0, 1]`
(`n ≥ 2`). -/
theorem fact_3_10 {ι : Type} [Fintype ι] [DecidableEq ι] (hn : 2 ≤ Fintype.card ι) (i : ι) :
    (haarState ι).map (fun ψ : ι → ℂ => ‖ψ i‖ ^ 2) =
      (volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity
        (fun x => ENNReal.ofReal (((Fintype.card ι : ℝ) - 1) * (1 - x) ^ (Fintype.card ι - 2))) := by sorry

end NoLowDegTest
