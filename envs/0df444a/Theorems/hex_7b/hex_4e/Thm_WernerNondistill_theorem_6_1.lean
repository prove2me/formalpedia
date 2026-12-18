-- Prove2me | Theorems.hex_7b.hex_4e.Thm_WernerNondistill_theorem_6_1
-- name    : WernerNondistill.theorem_6_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T08:44:14.516484+00:00
-- url     : https://prove2.me/theorems/7b4e3624-dc6f-55c5-a541-9b9e87e0eae0
-- title:
--   Theorem 6.1 — sharp rank-two partial-trace inequality $\|\mathrm{Tr}_UC\|_2^2+\|\mathrm{Tr}_VC\|_2^2\le2\|C\|_2^2+\frac12|\mathrm{Tr}C|^2$, jointly sharp
-- statement:
--   Let $U,V$ be finite-dimensional complex spaces (any dimensions) and $C\in L(U\otimes V)$ with $\mathrm{rank}C\le2$. Then
--   $$\|\mathrm{Tr}_UC\|_2^2+\|\mathrm{Tr}_VC\|_2^2\le2\|C\|_2^2+\tfrac12|\mathrm{Tr}C|^2\qquad(69).$$
--   If $\dim U,\dim V\ge2$, the constants are jointly sharp: for every $a<2$ and every $b$ some traceless $C$ of rank at most two has $\|\mathrm{Tr}_UC\|_2^2+\|\mathrm{Tr}_VC\|_2^2>a\|C\|_2^2+b|\mathrm{Tr}C|^2$; and for every $b<\frac12$ some $C$ of rank at most two has $\|\mathrm{Tr}_UC\|_2^2+\|\mathrm{Tr}_VC\|_2^2>2\|C\|_2^2+b|\mathrm{Tr}C|^2$.
--
--   Differences from the source:
--   - reading: the constants are jointly sharp → two clauses: the coefficient 2 cannot be lowered with any trace coefficient, already on traceless C; with 2 fixed, ½ cannot be lowered; reason: the proof on p. 12: v ⊥ w fixes 2 under Tr C = 0, then τ ≠ 0 fixes ½
-- source:
--   Bharti, Gajjala, Haug, Two-copy nondistillability of Werner states: sharp partial-trace inequalities and finite-copy extensions, arXiv:2607.24479v1, Theorem 6.1, p. 12

import Mathlib
import Definitions.hex_6f.hex_41.Def_WernerTwoCopy_PartialTrace
import Definitions.hex_fc.hex_a0.Def_WernerNondistill_MatrixBasics

/-!
Bharti, Gajjala, Haug, arXiv:2607.24479v1, Theorem 6.1, p. 12: "Let `C ∈ L(U ⊗ V)` satisfy `rank C ≤ 2`. Then
`‖Tr_U C‖₂² + ‖Tr_V C‖₂² ≤ 2‖C‖₂² + ½|Tr C|²` (69). If `dim U, dim V ≥ 2`, the constants are jointly
sharp."

"Jointly sharp" as in the proof (p. 12): with `v ⊥ w` the coefficient 2 cannot be lowered even under
`Tr C = 0`; once 2 is fixed, `τ ≠ 0` shows the coefficient ½ cannot be lowered.
-/

open Matrix
open WernerTwoCopy

namespace WernerNondistill

/-- **Theorem 6.1** (sharp rank-two partial-trace inequality). For finite-dimensional `U, V` and every
`C ∈ L(U ⊗ V)` with `rank C ≤ 2`, `‖Tr_U C‖₂² + ‖Tr_V C‖₂² ≤ 2‖C‖₂² + ½|Tr C|²`. If
`dim U, dim V ≥ 2`, the constants are jointly sharp: for every `a < 2` and every `b` some traceless `C`
of rank at most two violates `‖Tr_U C‖₂² + ‖Tr_V C‖₂² ≤ a‖C‖₂² + b|Tr C|²`, and for every `b < ½` some
`C` of rank at most two violates it with `a = 2`. -/
theorem theorem_6_1 {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] :
    (∀ C : Matrix (U × V) (U × V) ℂ, C.rank ≤ 2 →
      frobSq (tr1 C) + frobSq (tr2 C) ≤ 2 * frobSq C + 1 / 2 * ‖C.trace‖ ^ 2) ∧
    (2 ≤ Fintype.card U → 2 ≤ Fintype.card V →
      (∀ a b : ℝ, a < 2 → ∃ C : Matrix (U × V) (U × V) ℂ, C.rank ≤ 2 ∧ C.trace = 0 ∧
        a * frobSq C + b * ‖C.trace‖ ^ 2 < frobSq (tr1 C) + frobSq (tr2 C)) ∧
      (∀ b : ℝ, b < 1 / 2 → ∃ C : Matrix (U × V) (U × V) ℂ, C.rank ≤ 2 ∧
        2 * frobSq C + b * ‖C.trace‖ ^ 2 < frobSq (tr1 C) + frobSq (tr2 C))) := by sorry

end WernerNondistill
