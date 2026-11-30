-- Prove2me | Theorems.hex_4b.hex_16.Thm_FiniteMagmaE677_t226_bounded_primal_latin_comparison
-- name    : FiniteMagmaE677.t226_bounded_primal_latin_comparison
-- status  : Open
-- author  : @omegaestable
-- created : 2026-11-29T01:40:11.586126+00:00
-- url     : https://prove2.me/theorems/4b16a5ce-b85d-527b-b48c-cfc6e35e9151
-- title:
--   T226 — A bounded primal–Latin comparison
-- statement:
--   Every chosen E255 failure in a finite E677 magma transfers to a finite primal E677 counterexample with a distinguished bad row that fixes all but boundedly many points; each fixed point has a bijective right column. On the same finite carrier there is a primal Latin E677 comparison differing from the counterexample in only boundedly many entries of each row and column.
--
--   This Lean target records the bounded primal/Latin comparison conclusion. The exact surgery formula and prescribed diagonal-period refinements of T226 are not included.
-- source:
--   T226, theory/00-spine/ROW_SURGERY_AND_FIXER_COUNTS.md, “Boundedly many exceptions in primal counterexamples” and “A Latin comparison on the same carrier”, 2026-11-22.

import Definitions.hex_28.hex_99.Def_E677TheoremSeries

set_option autoImplicit false

universe u

theorem FiniteMagmaE677.t226_bounded_primal_latin_comparison
    {α : Type u} [Fintype α] [Nonempty α] (op : α → α → α) (bad : α)
    (h : FiniteMagmaE677.E677 op) :
    E677TheoremSeries.T226Conclusion op bad := by sorry
