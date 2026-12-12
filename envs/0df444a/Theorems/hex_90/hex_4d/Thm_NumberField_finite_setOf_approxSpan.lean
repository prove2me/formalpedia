-- Prove2me | Theorems.hex_90.hex_4d.Thm_NumberField_finite_setOf_approxSpan
-- name    : NumberField.finite_setOf_approxSpan
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-12T07:00:51.765169+00:00
-- url     : https://prove2.me/theorems/904daf54-cc63-51d7-9ce1-702f6cad6713
-- title:
--   Finitely many approximation spans of codimension one
-- statement:
--   Let $K$ be a number field with an ordered coordinate set of size $n+1$, where $n\ge1$. At every infinite place and each finite place in a fixed finite set $S$, fix $n+1$ independent $K$-linear forms $L_{v,i}$ and real exponents $c_{v,i}$. Suppose their sum, weighted by the infinite-place multiplicities and counting finite places once, is at most $-\varepsilon/2$ for some $\varepsilon>0$. For each real $Q\ge1$, span the vectors integral outside $S$ with $|L_{v,i}(x)|_v\le Q^{c_{v,i}}$ at the specified places. Among all these levels, the spans of dimension exactly $n$ form a finite set.
-- source:
--   Ralf Stephan, Subspace Theorems, NumberField.finite_setOf_approxSpan, https://github.com/rwst/Subspace-Theorems/blob/c98e05fbc89b07c4fca5f45e9a1d0bf7ac97c0ba/DiophantineApproximation/PenultimateMinimum.lean (Apache 2.0). Adapted to Lean 4.33.1 with the imported height definitions. Part of the proof of the integer-vector subspace theorem https://prove2.me/theorems/fce873f8-d594-4fb4-8f8a-e6c58c6ee72d.

import Definitions.hex_0e.hex_46.Def_Stephan_subspace_height_data

set_option autoImplicit false

section

open Finset Module

noncomputable section

namespace NumberField

open MvPolynomial Height exteriorPower

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
  [LinearOrder ι] [Nonempty ι]

omit [DecidableEq ι]

theorem finite_setOf_approxSpan {n : ℕ} (hn : 1 ≤ n) (hcard : Fintype.card ι = n + 1)
    {Sfin : Finset (FinitePlace K)} {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    {cf : AbsoluteValue K ℝ → ι → ℝ}
    (hLinf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLfin : ∀ w ∈ Sfin, LinearIndependent K (L w.1))
    {ε : ℝ} (hε : 0 < ε) (hweight : approxWeight Sfin cf ≤ -ε / 2) :
    {V : Submodule K (ι → K) | ∃ Q : ℝ, 1 ≤ Q ∧
      Module.finrank K (approxSpan Sfin L cf Q) = n ∧ V = approxSpan Sfin L cf Q}.Finite := by sorry

end NumberField

end

end
