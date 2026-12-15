-- Prove2me | Theorems.hex_a6.hex_6b.Thm_RamanujanLostNotebook_PartII_entry_2_3_3
-- name    : RamanujanLostNotebook.PartII.entry_2_3_3
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T02:30:21.517217+00:00
-- url     : https://prove2.me/theorems/a66b5366-8ff7-41eb-8bcf-82e49887e1cf
-- title:
--   A q-hypergeometric expression for psi over phi
-- statement:
--   Let q be complex with |q|<1. Put φ(z)=∑_{k∈ℤ}z^{k²} and ψ(z)=∑_{k≥0}z^{k(k+1)/2}. The relevant theta series converge absolutely, φ(−q)≠0, and ∑_{n≥0}(−q;q)_n²q^{n(n+1)/2}/((q;q)_n(q;q²)_{n+1}) converges absolutely to ψ(q²)/φ(−q). Differs from the printed source: we make |q|<1 explicit and include convergence and φ(−q)≠0 in the conclusion. This is our domain clarification; the printed formula is unchanged. The pre-compile audit confirmed the printed formula and chapter disk, with largest author-expression residual 4.58e−100 (at least 90 agreeing digits) and q=0 giving 1=1.
--
--   **Discrepancy from the printed source.** Differs from the printed source: we make |q|<1 explicit and include convergence and φ(−q)≠0 in the conclusion. This is our domain clarification; the printed formula is unchanged. The pre-compile audit confirmed the printed formula and chapter disk, with largest author-expression residual 4.58e−100 (at least 90 agreeing digits) and q=0 giving 1=1.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 2, Entry 2.3.3, p. 48.

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_14.hex_22.Def_RamanujanLostNotebook_PartII_shared_thetaPhi
import Definitions.hex_6d.hex_49.Def_RamanujanLostNotebook_PartII_shared_thetaPsi

namespace RamanujanLostNotebook.PartII
theorem entry_2_3_3 (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun k : ℕ => (q ^ 2) ^ (k * (k + 1) / 2)) ∧
    Summable (fun k : ℤ => (-q) ^ (k.natAbs ^ 2)) ∧
    thetaPhi (-q) ≠ 0 ∧
    HasSum (fun n : ℕ => (qPoch (-q) q n) ^ 2 * q ^ (n * (n + 1) / 2) /
      (qPoch q q n * qPoch q (q ^ 2) (n + 1))) (thetaPsi (q ^ 2) / thetaPhi (-q)) := by sorry
end RamanujanLostNotebook.PartII
