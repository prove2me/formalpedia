-- Prove2me | Theorems.hex_68.hex_8a.Thm_NSWUGHard_claim_3_2
-- name    : NSWUGHard.claim_3_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:58:56.315457+00:00
-- url     : https://prove2.me/theorems/688affe4-fb2a-5293-9bfc-59bda67d6576
-- title:
--   Claim 3.2 — η'_ε is balanced, pairwise independent, bounded below by ε/81, and has a zero coordinate with probability ≥ 1 − ε
-- statement:
--   For every $\varepsilon\in(0,1)$, the distribution $\eta'_\varepsilon=(1-\varepsilon)\eta+\varepsilon\mu$ on $\{0,1,2\}^4$ satisfies: (i) $\eta'_\varepsilon$ is balanced and pairwise independent; (ii) $\eta'_\varepsilon(w)\ge\varepsilon/81$ for every $w\in\{0,1,2\}^4$; (iii) for $(a,b,c,d)\sim\eta'_\varepsilon$, at least one of $a,b,c,d$ is $0$ with probability at least $1-\varepsilon$.
--
--   Differences from the source:
--   - generalization: ε is a small rational constant ε ∈ (0, 1) (Section 3 standing assumption, p. 10) → every real ε ∈ (0, 1); reason: rationality is never used; the rational case is a special case
--   - encoding: coordinates 1, …, k and labels [R] = {1, …, R} → Fin k and Fin R (indexed from 0); reason: Lean indexing; the same objects
-- source:
--   Vignesh Viswanathan, Improved Hardness Results for Nash Social Welfare, Budgeted Allocation and GAP via the Unique Games Conjecture, arXiv:2605.27098v2, Claim 3.2, p. 10 (PDF 10)

import Mathlib
import Definitions.hex_f5.hex_24.Def_NSWUGHard_Balanced
import Definitions.hex_77.hex_d7.Def_NSWUGHard_Eta

noncomputable section
open Classical

namespace NSWUGHard

/-- **Claim 3.2** (arXiv:2605.27098v2, p. 10). For `ε ∈ (0, 1)`: (i) `η'_ε` is balanced and
pairwise independent; (ii) `η'_ε(w) ≥ ε/81` for every `w ∈ {0,1,2}^4`; (iii) a sample
`(a, b, c, d) ∼ η'_ε` has at least one coordinate equal to `0` with probability at least
`1 − ε`. -/
theorem claim_3_2 (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    IsBalanced (q := 2) (k := 4) (etaPrime ε) ∧
      IsPairwiseIndependent (q := 2) (k := 4) (etaPrime ε) ∧
      (∀ w : Fin 4 → Fin 3, ε / 81 ≤ etaPrime ε w) ∧
      1 - ε ≤ ∑ w ∈ Finset.univ.filter (fun w : Fin 4 → Fin 3 => ∃ t, w t = 0), etaPrime ε w := by sorry

end NSWUGHard
