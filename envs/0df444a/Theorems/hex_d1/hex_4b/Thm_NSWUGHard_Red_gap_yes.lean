-- Prove2me | Theorems.hex_d1.hex_4b.Thm_NSWUGHard_Red_gap_yes
-- name    : NSWUGHard.Red.gap_yes
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T05:02:41.794935+00:00
-- url     : https://prove2.me/theorems/d14b5a4e-ace5-5bc6-ab21-1c1e7d5fa347
-- title:
--   YES case of Theorem 1.3 for the concrete GAP instance
-- statement:
--   Under the YES case of Conjecture 2.1 (bi-regular, $R\ge1$, an edge, $0\le\delta\le\varepsilon<1$), the concrete GAP instance (large goods of value $\frac{32/27}{|A|3^R}$ and size $1$, other goods of small positive size, capacities $1$) has nonnegative data and a feasible allocation of utilitarian welfare at least
--   $$\frac{145}{81}-\varepsilon.$$
-- source:
--   arXiv:2605.27098v2 (Viswanathan, Improved Hardness Results for Nash Social Welfare, Budgeted Allocation and GAP via the Unique Games Conjecture), proof of Theorem 1.3 (YES Case), p. 21

import Mathlib
import Definitions.hex_79.hex_2c.Def_NSWUGHard_Concrete

noncomputable section
open Classical

namespace NSWUGHard.Red

/-- YES case of Theorem 1.3 for the concrete GAP instance: a feasible allocation of welfare at least
`145/81 − ε`. -/
theorem gap_yes (ε δ : ℚ) (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 ≤ δ) (hδε : δ ≤ ε)
    (L : UGInstance) (hR : 0 < L.R) (hreg : L.IsBiregular) (hE : L.E.Nonempty)
    (hYes : L.Yes (δ : ℝ)) :
    (L.cGap ε δ).Nonneg ∧ ∃ X : Allocation (Fin (L.cGap ε δ).n) (Fin (L.cGap ε δ).m),
      GapFeasible (fun g => ((L.cGap ε δ).size g : ℝ)) (fun i => ((L.cGap ε δ).cap i : ℝ)) X ∧
      (145 / 81 - ε : ℝ) ≤ utilitarianWelfare (L.cGap ε δ).realVal X := by sorry

end NSWUGHard.Red
