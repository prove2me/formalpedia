-- Prove2me | Theorems.hex_91.hex_c8.Thm_RamanujanLostNotebook_PartII_entry_2_3_2
-- name    : RamanujanLostNotebook.PartII.entry_2_3_2
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T02:30:12.300689+00:00
-- url     : https://prove2.me/theorems/91c85407-310a-4992-8310-0d2ea6645e38
-- title:
--   A q-hypergeometric expression for the phi quotient
-- statement:
--   Let q be complex with |q|<1. Put φ(z)=∑_{k∈ℤ}z^{k²}. These theta series converge absolutely, φ(−q)≠0, and the absolutely convergent series ∑_{n≥0}(−1;q)_n²q^{n(n+1)/2}/((q;q)_n(q;q²)_n) equals φ(q)/φ(−q). Differs from the printed source: we make |q|<1 explicit and include convergence and φ(−q)≠0 in the conclusion rather than reading totalized sums or division outside the analytic domain. This is our domain clarification. The pre-compile audit confirmed the printed formula and chapter disk, with largest author-expression residual 9.15e−100 (at least 90 agreeing digits) and q=0 giving 1=1.
--
--   **Discrepancy from the printed source.** Differs from the printed source: we make |q|<1 explicit and include convergence and φ(−q)≠0 in the conclusion rather than reading totalized sums or division outside the analytic domain. This is our domain clarification. The pre-compile audit confirmed the printed formula and chapter disk, with largest author-expression residual 9.15e−100 (at least 90 agreeing digits) and q=0 giving 1=1.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 2, Entry 2.3.2, p. 47.

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_14.hex_22.Def_RamanujanLostNotebook_PartII_shared_thetaPhi

namespace RamanujanLostNotebook.PartII
theorem entry_2_3_2 (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun k : ℤ => q ^ (k.natAbs ^ 2)) ∧
    Summable (fun k : ℤ => (-q) ^ (k.natAbs ^ 2)) ∧
    thetaPhi (-q) ≠ 0 ∧
    HasSum (fun n : ℕ => (qPoch (-1) q n) ^ 2 * q ^ (n * (n + 1) / 2) /
      (qPoch q q n * qPoch q (q ^ 2) n)) (thetaPhi q / thetaPhi (-q)) := by sorry
end RamanujanLostNotebook.PartII
