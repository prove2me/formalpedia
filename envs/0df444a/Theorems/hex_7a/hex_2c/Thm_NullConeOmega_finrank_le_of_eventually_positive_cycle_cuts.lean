-- Prove2me | Theorems.hex_7a.hex_2c.Thm_NullConeOmega_finrank_le_of_eventually_positive_cycle_cuts
-- name    : NullConeOmega.finrank_le_of_eventually_positive_cycle_cuts
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T01:04:24.266869+00:00
-- url     : https://prove2.me/theorems/7a2c30a9-538e-4706-8d9a-f9e37336634b
-- title:
--   Finite-anchor dimension ceiling from eventual positivity of cycle cuts
-- statement:
--   Let a Hilbert basis be partitioned into $m$ bands. Its weights lie between a positive floor $c$ and 1. Assume the padded-cut boost estimate, its numerical smallness condition, and strict positivity on all nonempty cuts containing a fixed finite anchor $F_0$. Then the Hilbert space is finite-dimensional. An empty anchor forces dimension zero. For a nonempty anchor and padding factor $r$, the dimension is at most $|F_0|(1+(m-1)(r-1))-m$, with subtraction in the natural numbers.
-- source:
--   Lexa (AlyciaBHZ), The Omega Institute, trureturing PR 34555. Port of the upstream theorem preserving its band parameters, variance inequality, positivity on anchor extensions, empty-anchor case, and numerical ceiling. Source revision e6525d749a1540aaee35cf5b41cc0dfd92c9bfa9, Apache 2.0. https://github.com/the-omega-institute/trureturing/pull/34555

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Data.Fintype.EquivFin

open scoped BigOperators InnerProductSpace ComplexOrder

theorem NullConeOmega.finrank_le_of_eventually_positive_cycle_cuts {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [DecidableEq ι] {m : ℕ}
    (b : HilbertBasis ι ℂ H)
    (band : ι → Fin m) (w : ι → ℝ) (cutoffAmplitude : Finset ι → ℝ)
    (K δ c d D : ℝ) (r : ℕ) (F₀ : Finset ι)
    (hc : 0 < c) (hδ : 0 < δ) (hK : 0 ≤ K) (hd : 0 ≤ d) (hD : 0 ≤ D)
    (hr : 2 ≤ r) (hw : ∀ i, w i ∈ Set.Icc c 1)
    (hsmall : K ^ 2 * (d ^ 2 + D ^ 2 / ((r : ℝ) * c)) ≤ δ ^ 2 / 4)
    (hboost : ∀ (F : Finset ι) (j : Fin m), F.Nonempty →
      (F.filter (fun i => band i ≠ j)).card * r ≤ F.card →
      cutoffAmplitude F ≤
        (∑ i ∈ F, w i) *
          (K * Real.sqrt
            ((∑ i ∈ F, w i * (if band i = j then d else D) ^ 2) /
              (∑ i ∈ F, w i)) - δ / 2))
    (hpositive : ∀ F, F₀ ⊆ F → F.Nonempty → 0 < cutoffAmplitude F) :
    FiniteDimensional ℂ H ∧
      (F₀.card = 0 → Module.finrank ℂ H = 0) ∧
      (F₀.card > 0 → Module.finrank ℂ H ≤ F₀.card * (1 + (m - 1) * (r - 1)) - m) := by sorry
