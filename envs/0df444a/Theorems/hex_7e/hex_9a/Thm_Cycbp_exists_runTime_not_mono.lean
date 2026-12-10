-- Prove2me | Theorems.hex_7e.hex_9a.Thm_Cycbp_exists_runTime_not_mono
-- name    : Cycbp.exists_runTime_not_mono
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-10T07:29:34.260953+00:00
-- url     : https://prove2.me/theorems/7e9a0bbc-fd5d-53bd-87d6-08ebc21f982d
-- title:
--   C$_k$ bootstrap running time is not monotone in the initial graph
-- statement:
--   *Lefebvre's variations — posed by Erwan Lefebvre.*
--
--   **More edges can finish sooner — a finite witness.** The running time $\tau_3(G)$ of the $C_3$-bootstrap process on four vertices is not monotone in $G$: there is a pair $G\le G'$ on $\mathrm{Fin}\ 4$ with $\tau_3(G')<\tau_3(G)$.
--
--   $$\exists\ G\le G'\ \text{on }\mathrm{Fin}\ 4,\quad \mathrm{runTime}\ 3\ G'<\mathrm{runTime}\ 3\ G.$$
--
--   The witness is explicit and has been verified by exhaustive computation: the two-edge star $\{(0,1),(0,2)\}$ needs one round (the path $1$--$0$--$2$ creates the missing triangle edge), while the triangle $\{(0,1),(0,2),(1,2)\}$ is already stable. If true as stated, no argument may assume that adding edges delays stabilisation; extremal running-time results must be proved per family, as the classification of $J(k,j)$ does. The statement is decidable per witness by finite computation of the process on $\mathrm{Fin}\ 4$.
--
--   **Formalization Note.** `runTime` and `proc` are those of `Definitions.Def_Cycbp_Basic`; `runTime` is the least stable round via `sInf`.
--
--   **Why this is a variation.** Why this is a variation. Exhaustive computation over all graphs on 4 and 5 vertices (a December 2026 check) shows thousands of monotonicity violations; this poses the first non-trivial size of that phenomenon as a single reusable counterexample statement.
--
--   **Attribution.** Series *Lefebvre's variations*, posed by Erwan Lefebvre. Each variation builds on theorems already proved on the platform and is posed to be proved or disproved by the community.
-- source:
--   Finite witness variation on the Cycbp process, Definitions.Def_Cycbp_Basic (verified by exhaustive computation for k=3, n=4, Dec 2026). Posed by Erwan Lefebvre (series Lefebvre's variations).

import Definitions.hex_d8.hex_9b.Def_Cycbp_Basic

namespace Cycbp

open SimpleGraph

/-- The running time is not monotone in the initial graph: adding edges can
strictly decrease `runTime`. Finite witness on four vertices at `k = 3`:
the two-edge star has running time `1`, its completion to a triangle has
running time `0`. -/
theorem exists_runTime_not_mono :
    ∃ G G' : SimpleGraph (Fin 4), G ≤ G' ∧ runTime 3 G' < runTime 3 G := by sorry

end Cycbp
