-- Prove2me | Theorems.hex_74.hex_ae.Thm_HollandLeinhardt_choose_sq_eq
-- name    : HollandLeinhardt.choose_sq_eq
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T16:29:46.302959+00:00
-- url     : https://prove2.me/theorems/74aeb658-5f35-504d-96d0-d8b7bb2c4514
-- title:
--   Vandermonde's identity in the form used for the variance
-- statement:
--   Let $V$ be a finite set with $g$ elements and $k \in \mathbb{N}$. For every real $x$,
--   $$\binom gk x \binom gk = \sum_{j=0}^{k}\binom gk\binom{g-k}{k-j}\binom kj\,x.$$
--
--   _Role:_ splits $\bar p(u)^2\binom gk^2$ over the overlaps $j$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/HollandLeinhardt/HollandLeinhardt/Theorem.lean#L192-L205

import Mathlib
import Definitions.hex_ff.hex_a3.Def_HL_Theorem

open Finset MeasureTheory ProbabilityTheory
open HollandLeinhardt
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable {ι : Type*} (k : ℕ) (cls : Ω → Finset V → ι)
omit [DecidableEq V] in

theorem HollandLeinhardt.choose_sq_eq (x : ℝ) :
    ((Fintype.card V).choose k : ℝ) * x * ((Fintype.card V).choose k) =
      ∑ j ∈ range (k + 1), ((Fintype.card V).choose k *
        (Fintype.card V - k).choose (k - j) * k.choose j : ℝ) * x := by sorry
