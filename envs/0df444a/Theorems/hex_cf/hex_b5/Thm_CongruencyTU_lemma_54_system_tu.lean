-- Prove2me | Theorems.hex_cf.hex_b5.Thm_CongruencyTU_lemma_54_system_tu
-- name    : CongruencyTU.lemma_54_system_tu
-- status  : Proved
-- author  : @joaobasso
-- created : 2026-12-18T06:40:42.894736+00:00
-- url     : https://prove2.me/theorems/cfb5614e-6f98-516f-a16a-d1c5c2ad2f90
-- title:
--   Lemma 54 support: the 3-sum system with rows $\alpha+\beta$, $\alpha$, $\beta$ is totally unimodular
-- statement:
--   **Total unimodularity of the narrowed system** (supporting Lemma 54 of Nägele–Santiago–Zenklusen).
--
--   Let $F$ be a valid problem of form (1): the summands $\begin{pmatrix} A & e & e\\ h^\top & 0 & 1\end{pmatrix}$ and $\begin{pmatrix} 0 & 1 & f^\top \\ g & g & B\end{pmatrix}$ are totally unimodular. The constraint matrix of the relaxation of (1) in the variables $(x_A, x_B)$ is their 3-sum
--   $$M = \begin{pmatrix} A & e f^\top \\ g h^\top & B \end{pmatrix}.$$
--   **Claim.** The matrix obtained by appending to $M$ the three rows that express $\alpha+\beta = h^\top x_A + f^\top x_B$, $\alpha = f^\top x_B$ and $\beta = h^\top x_A$,
--   $$N = \begin{pmatrix} A & e f^\top \\ g h^\top & B \\ h^\top & f^\top \\ 0 & f^\top \\ h^\top & 0 \end{pmatrix},$$
--   is totally unimodular.
--
--   **Role.** The hexagon constraints $\ell_0 \le \alpha+\beta \le u_0$, $\ell_1\le\alpha\le u_1$, $\ell_2\le\beta\le u_2$ of (21) are rows of $N$ and their negations. So $\Pi_{\text{narrowed}}$ is the projection of the integer points of a TU system, and the extremes of $\alpha$, $\beta$, $\alpha+\beta$ over it are LP optima. A random search over small instances found no counterexample. A natural proof writes $N$ itself as a 3-sum, with $A$ extended by the rows $0$ and $h^\top$ (with $e$-entries $1$) and $B$ by a zero row (with $g$-entry $1$), and uses that 3-sums of TU matrices are TU.
--
--   **Formalization note.** $N$ is `fromRows (sum3 A e f g h B) N₃`, where row $i$ of `N₃` is $(h^\top, f^\top)$, $(0, f^\top)$, $(h^\top, 0)$ for $i = 0, 1, 2$.
-- source:
--   Nägele, Santiago, Zenklusen, Congruency-Constrained TU Problems Beyond the Bimodular Case, arXiv:2109.03148v3, Lemma 54 (p.37, PDF p.38) with the setup (21) on pp.36-37, form (1) and Definition 12 (3-sums, p.8).

import Mathlib
import Definitions.hex_c8.hex_6a.Def_CongruencyTU_Instance
import Definitions.hex_e0.hex_fe.Def_CongruencyTU_Sums
import Definitions.hex_e7.hex_5d.Def_CongruencyTU_Pattern

open Matrix

namespace CongruencyTU

theorem lemma_54_system_tu (F : Form1) (hF : F.Valid) :
    (Matrix.fromRows (sum3 F.A F.e F.f F.g F.h F.B)
      (Matrix.of fun (i : Fin 3) (j : Fin F.nA ⊕ Fin F.nB) =>
        Sum.elim (fun a => if i = 1 then 0 else F.h a) (fun b => if i = 2 then 0 else F.f b) j)
      ).IsTotallyUnimodular := by sorry

end CongruencyTU
