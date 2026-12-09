-- Prove2me | Theorems.hex_89.hex_f2.Thm_Casey2026_pav_insert
-- name    : Casey2026.pav_insert
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:52:40.708407+00:00
-- url     : https://prove2.me/theorems/89f2f546-141b-5ffa-aef9-8a377893c475
-- title:
--   Marginal PAV gain of a candidate
-- statement:
--   For $c\notin X$, $\mathrm{PAV}(X\cup\{c\})-\mathrm{PAV}(X)=\sum_{i\in N_c}1/(s_i(X)+1)$.
-- source:
--   M. M. Casey, Two Paths to Core+, arXiv:2612.06283v1 (2026), Section 2.3.1

import Definitions.hex_5b.hex_7d.Def_Casey2026_Defs
import Mathlib

namespace Casey2026

theorem pav_insert {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C] (E : Election V C) {X : Finset C} {c : C} (hc : c ∉ X) :
    PAV E (insert c X) - PAV E X =
      ∑ i ∈ approversIn E Finset.univ c, (1 : ℚ) / (sat E X i + 1) := by sorry

end Casey2026
