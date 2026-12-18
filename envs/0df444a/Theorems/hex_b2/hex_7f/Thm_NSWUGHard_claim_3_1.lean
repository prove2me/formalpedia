-- Prove2me | Theorems.hex_b2.hex_7f.Thm_NSWUGHard_claim_3_1
-- name    : NSWUGHard.claim_3_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:58:54.521675+00:00
-- url     : https://prove2.me/theorems/b27fe8c7-006f-5570-a22f-4ecb932f7edf
-- title:
--   Claim 3.1 — η is balanced and pairwise independent, and its support always has a zero coordinate
-- statement:
--   The distribution $\eta$ on $\{0,1,2\}^4$ (uniform on the tuples $(a,b,a+b,a+2b)$ modulo $3$) satisfies: (i) $\eta$ is balanced and pairwise independent; (ii) for $(a,b,c,d)\sim\eta$, at least one of $a,b,c,d$ is $0$ with probability $1$ (the $\eta$-mass of the tuples having a zero coordinate is $1$).
--
--   Differences from the source:
--   - encoding: coordinates 1, …, k and labels [R] = {1, …, R} → Fin k and Fin R (indexed from 0); reason: Lean indexing; the same objects
--   - encoding: "with probability 1" → the η-mass of the tuples with some zero coordinate equals 1; reason: η is a finite distribution
-- source:
--   Vignesh Viswanathan, Improved Hardness Results for Nash Social Welfare, Budgeted Allocation and GAP via the Unique Games Conjecture, arXiv:2605.27098v2, Claim 3.1, p. 10 (PDF 10)

import Mathlib
import Definitions.hex_f5.hex_24.Def_NSWUGHard_Balanced
import Definitions.hex_77.hex_d7.Def_NSWUGHard_Eta

noncomputable section
open Classical

namespace NSWUGHard

/-- **Claim 3.1** (arXiv:2605.27098v2, p. 10). (i) `η` is balanced and pairwise independent (as a
distribution on `{0,1,2}^4`); (ii) a sample `(a, b, c, d) ∼ η` has at least one coordinate equal
to `0` with probability `1`. -/
theorem claim_3_1 :
    IsBalanced (q := 2) (k := 4) eta ∧ IsPairwiseIndependent (q := 2) (k := 4) eta ∧
      ∑ w ∈ Finset.univ.filter (fun w : Fin 4 → Fin 3 => ∃ t, w t = 0), eta w = 1 := by sorry

end NSWUGHard
