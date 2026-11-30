-- Prove2me | Theorems.hex_80.hex_fb.Thm_Kyprianou_Ch06_Bridges_completedExtremaUniqueOfSeparatedSupremaV2
-- name    : Kyprianou.Ch06.Bridges.completedExtremaUniqueOfSeparatedSupremaV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T15:52:28.418436+00:00
-- url     : https://prove2.me/theorems/80fbead8-9074-574d-9c39-88976db756b5
-- title:
--   Separated interval suprema imply unique completed extrema
-- statement:
--   If two distinct completed maximum epochs exist, dense grid endpoints separate them. The approximating points show each separated interval has supremum equal to the full path supremum, contradicting separation.
-- source:
--   Kyprianou (2006), Theorem 6.16

import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
open Set
open scoped NNReal
set_option autoImplicit false

/-- Two distinct completed maximum epochs force equal maxima on two
separated subintervals, with endpoints chosen from any dense time grid. -/
theorem Kyprianou.Ch06.Bridges.completedExtremaUniqueOfSeparatedSupremaV2 (f : NNReal → Real) (e : NNReal)
    (d : Nat → NNReal)
    (hd : ∀ a b : NNReal, a < b → ∃ i : Nat, a < d i ∧ d i < b)
    (hb : BddAbove (f '' Icc 0 e))
    (hsep : ∀ i j : Nat, d i < d j → d j ≤ e →
      sSup (f '' Icc 0 (d i)) ≠ sSup (f '' Icc (d j) e)) :
    Set.Subsingleton {r : NNReal | r ≤ e ∧
      ∀ eps : Real, 0 < eps → ∃ u : NNReal, u ≤ e ∧
        |(u : Real)-(r : Real)| < eps ∧ sSup (f '' Icc 0 e)-eps < f u} := by
  sorry
