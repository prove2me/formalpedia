-- Prove2me | Theorems.hex_62.hex_8a.Thm_Cycbp_stepA_iterate
-- name    : Cycbp.stepA_iterate
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-10T07:29:35.619219+00:00
-- url     : https://prove2.me/theorems/628a14f2-1829-5311-8d55-9abd4cc80ce7
-- title:
--   C$_k$ bootstrap: iterating the Step A (Arc) certificate
-- statement:
--   *Lefebvre's variations — posed by Erwan Lefebvre.*
--
--   **Step A, iterated.** In the Cycbp series, $\mathrm{HoldsArc}\ k\ j\ i$ records that every arc pair of level $i$ (odd chord $j\ge 3$, window $[{-i},j+i]$ minus its exceptional pairs) is an edge at round $i$ of the $C_k$-bootstrap process on $J(k,j)$. The one-step theorem `Cycbp.stepA` (proved on the platform) advances the certificate from level $i$ to $i+1$ under $j\le 2i+1$ and $j+2i+2\le k$.
--
--   This variation iterates that step: for every $t$ with $j+2(i+t)+2\le k$,
--
--   $$\mathrm{HoldsArc}\ k\ j\ i\ \Longrightarrow\ \mathrm{HoldsArc}\ k\ j\ (i+t).$$
--
--   If true, the arc certificate persists across its whole admissible range in one statement, which is the form the finishing step (`Cycbp.stepA_last`, `Cycbp.Arc_finish`) consumes. A disproof is a finite instance $(k,j,i,t)$ on $\mathrm{Fin}\ k$ where the certificate holds at level $i$ and fails at level $i+t$.
--
--   **Formalization Note.** `HoldsArc` is that of `Definitions.Def_Cycbp_ChordA`; no new definition is introduced.
--
--   **Why this is a variation.** Why this is a variation. `Cycbp.stepA` was proved in the December 2026 Cycbp wave; this statement composes that single step $t$ times, completing the iteration programme alongside `Cycbp.stepP_iterate` and `Cycbp.stepE_iterate`.
--
--   **Attribution.** Series *Lefebvre's variations*, posed by Erwan Lefebvre. Each variation builds on theorems already proved on the platform and is posed to be proved or disproved by the community.
-- source:
--   Variation on Cycbp.stepA (Proved on Prove2Me, Cycbp wave, Dec 2026), Definitions.Def_Cycbp_ChordA. Posed by Erwan Lefebvre (series Lefebvre's variations).

import Definitions.hex_f1.hex_36.Def_Cycbp_ChordA

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

/-- Iteration of Step A (`Cycbp.stepA`, Proved): the arc certificate `Arc(i)`
propagates to every level `i + t` that still fits below `k`. -/
theorem stepA_iterate {k j i t : ℕ} (hk5 : 5 ≤ k) (hj3 : 3 ≤ j) (hjo : j % 2 = 1)
    (hi : j ≤ 2 * i + 1) (ht : j + 2 * (i + t) + 2 ≤ k) (H : HoldsArc k j i (by omega)) :
    HoldsArc k j (i + t) (by omega) := by sorry

end Cycbp
