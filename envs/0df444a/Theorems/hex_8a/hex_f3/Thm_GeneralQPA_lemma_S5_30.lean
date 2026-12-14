-- Prove2me | Theorems.hex_8a.hex_f3.Thm_GeneralQPA_lemma_S5_30
-- name    : GeneralQPA.lemma_S5_30
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-07T09:30:01.668692+00:00
-- url     : https://prove2.me/theorems/8af3c6f9-5e36-5711-89a0-6b721f2abd07
-- title:
--   Lemma S5.30 — linear lower bounds for falling and rising factorials
-- statement:
--   For $M\in\mathbb Z_{\ge0}$, $A,B\ge0$ with $A\ge B+M$,
--
--   $$(A-B)^{\underline M}\ge A^{\underline M}\Big(1-\frac{MB}{A}\Big),\qquad (A-B)^{\overline M}\ge A^{\overline M}\Big(1-\frac{MB}{A+M-1}\Big),$$
--
--   where $x^{\underline M}=x(x-1)\cdots(x-M+1)$ and $x^{\overline M}=x(x+1)\cdots(x+M-1)$.
--
--   Differences from the source:
--   - encoding: x^{\underline M}, x^{\overline M} → Mathlib descPochhammer, ascPochhammer evaluated at x; reason: the same polynomials (A = 0 forces M = B = 0, where both sides are 1 in Lean)
-- source:
--   Li, Theil, Harrow, Chuang, Quantum Purity Amplification for Arbitrary Eigenstates and Multiple Outputs, arXiv:2605.21570v2, Lemma S5.30, p. 57 (PDF 73)

import Mathlib
import Definitions.hex_e6.hex_4f.Def_GeneralQPA_Diagrams

namespace GeneralQPA

open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

/-- Lemma S5.30 (Linearization of Pochhammer symbols), PDF 73. For `M ∈ ℤ_{≥0}`, `A, B ≥ 0` and
`A ≥ B + M`: `(A − B)^{\underline{M}} ≥ A^{\underline{M}} (1 − MB/A)` and
`(A − B)^{\overline{M}} ≥ A^{\overline{M}} (1 − MB/(A + M − 1))` (Eq. (S421)). -/
theorem lemma_S5_30 (M : ℕ) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : B + M ≤ A) :
    falling (A - B) M ≥ falling A M * (1 - M * B / A) ∧
      rising (A - B) M ≥ rising A M * (1 - M * B / (A + M - 1)) := by sorry

end GeneralQPA
