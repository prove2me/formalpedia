-- Prove2me | Theorems.hex_65.hex_f4.Thm_Cycbp_stepP_iterate
-- name    : Cycbp.stepP_iterate
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-10T07:26:10.429561+00:00
-- url     : https://prove2.me/theorems/65f4224e-5469-58fe-87c0-4b233c23d31b
-- title:
--   C$_k$ bootstrap: iterating the Step P (Bip) certificate
-- statement:
--   *Lefebvre's variations — posed by Erwan Lefebvre.*
--
--   **Step P, iterated.** In the $C_k$-bootstrap process on the cycle with a chord studied in the Cycbp series, the predicate $\mathrm{HoldsBip}\ k\ j\ i$ says that every bichromatic pair of the level-$i$ window is already an edge at round $i$. The one-step theorem `Cycbp.stepP` (proved on the platform) advances this certificate from level $i$ to level $i+1$ under the room hypothesis $2i+3\le j$.
--
--   This variation iterates that step. For $5\le k$, $1\le i$, $2j+1\le k$, and every $t$ with $2(i+t)+2\le j$:
--
--   $$\mathrm{HoldsBip}\ k\ j\ i\ \Longrightarrow\ \mathrm{HoldsBip}\ k\ j\ (i+t).$$
--
--   If true, the whole bichromatic window is certified in one statement instead of step by step, which is the form consumed by the hub transition (`Cycbp.stepP_hub`). A disproof would exhibit levels $k,j,i,t$ satisfying the hypotheses where the certificate is present at level $i$ but absent at level $i+t$; checking such an instance is a finite computation on $\mathrm{Fin}\ k$.
--
--   **Formalization Note.** `HoldsBip` and the ambient graph `JJ k j i` are those of `Definitions.Def_Cycbp_ChordP`; no new definition is introduced.
--
--   **Why this is a variation.** Why this is a variation. `Cycbp.stepP` was proved in the December 2026 Cycbp wave; this statement composes that single step $t$ times so that later rungs of the ladder (hub, cluster, arc) can be consumed at any level directly.
--
--   **Attribution.** Series *Lefebvre's variations*, posed by Erwan Lefebvre. Each variation builds on theorems already proved on the platform and is posed to be proved or disproved by the community.
-- source:
--   Variation on Cycbp.stepP (Proved on Prove2Me, Cycbp wave, Dec 2026), Definitions.Def_Cycbp_ChordP. Posed by Erwan Lefebvre (series Lefebvre's variations).

import Definitions.hex_dc.hex_40.Def_Cycbp_ChordP

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

/-- Iteration of Step P (`Cycbp.stepP`, Proved): the bichromatic certificate
`Bip(i)` propagates to every level `i + t` that still fits strictly below `j`. -/
theorem stepP_iterate {k j i t : Nat} (hk5 : 5 ≤ k) (hi : 1 ≤ i)
    (hjh : 2 * j + 1 ≤ k) (ht : 2 * (i + t) + 2 ≤ j) (H : HoldsBip k j i (by omega)) :
    HoldsBip k j (i + t) (by omega) := by sorry

end Cycbp
