-- Prove2me | Theorems.hex_7f.hex_2f.Thm_OpenProblems_QEDE018_WindowCount_square_witness_or_partition
-- name    : OpenProblems.QEDE018.WindowCount.square_witness_or_partition
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-05T18:30:05.787666+00:00
-- url     : https://prove2.me/theorems/7f2fa900-972b-5a0a-9a95-92d93cf7972b
-- title:
--   A matched square gives a periodic witness or an admissible slot partition
-- statement:
--   Fix $m\ge1$ labels $[m]=\{0,\dots,m-1\}$. A *slot* is a pair $(s,d)$ of a label $s$ and a direction $d\in\{N,E,S,W\}$ (indexed $0,1,2,3$); there are $4m$ slots. A *block family* is a finite set $Q$ of sets of slots; it is a *partition* (`part`) if its blocks are nonempty and every slot lies in exactly one block. Write $\operatorname{singles}(Q)$ for the number of one-slot blocks and $\operatorname{excess}(Q)=\sum_{B\in Q}\max(|B|-2,0)$. For permutations $r,u$ of $[m]$, $\operatorname{dis}(r,u)=\#\{s: u(r(s))\ne r(u(s))\}$; the horizontal pair block of $s$ is $\{(s,E),(r(s),W)\}$ and the vertical one is $\{(s,N),(u(s),S)\}$. A partition $Q$ is *$(D,e)$-admissible* if $\operatorname{singles}(Q)\le4D$, $\operatorname{excess}(Q)=e$, and there are permutations $r,u$ with $\operatorname{dis}(r,u)\le D+2(4D+3e)$ such that every two-slot block of $Q$ is a horizontal pair block of $r$ or a vertical pair block of $u$.
--
--   Let $T=(T_1,\dots,T_n)$ be Wang tiles over $[c]$ with edge colours $N,E,S,W$ (the setting of QED-E018), and let $\varphi:[m]\hookrightarrow[n]$ be injective. $T$ is *monochromatic on $Q$ through $\varphi$* (`monoOn`) if any two slots $(s,d),(s',d')$ in a common block of $Q$ carry the same colour: $d(T_{\varphi(s)})=d'(T_{\varphi(s')})$.
--
--   For $L\ge1$ and a labelling $g:[L]^2\to[m]$ of an $L\times L$ square, the *fringe* of $g$ is the number of labels that do not occur at any interior cell (a cell with both coordinates in $[1,L-2]$). The square *matches* $T$ through $\varphi$ if $E(T_{\varphi(g(p))})=W(T_{\varphi(g(p+(1,0)))})$ and $N(T_{\varphi(g(p))})=S(T_{\varphi(g(p+(0,1)))})$ whenever both cells lie in the square.
--
--   Let $m,L\ge1$, let $g:[L]^2\to[m]$ be surjective, and suppose the square matches $T$ through $\varphi$. Then either there are permutations $r,u$ of $[m]$ such that $(\varphi,r,u)$ is an injective periodic witness for $T$, or there is a partition $Q$ of the slots that is $(d,e)$-admissible with $d=\operatorname{fringe}(g)$ and $e=\operatorname{excess}(Q)$, on which $T$ is monochromatic through $\varphi$, and with
--   $$d\ge1\quad\text{or}\quad e\ge2.$$
--
--   This is the local structure step: the equality pattern forced by a matched square is almost a pair of commuting permutations, and the defect is controlled by the boundary-only labels and the excess.
-- source:
--   Intermediate result toward the QED-E018 open problem (Random Wang tiles), https://floration.github.io/QED/#QED-E018; mission https://prove2.me/missions/QED-E018%3A_Random_Wang_tiles

import Mathlib
import Definitions.hex_e1.hex_3e.Def_QED_E018
import Definitions.hex_59.hex_76.Def_QEDE018_witness
import Definitions.hex_00.hex_50.Def_QEDE018_window

namespace OpenProblems.QEDE018.WindowCount
open scoped BigOperators
theorem square_witness_or_partition {c n m L : ℕ} (hm : 1 ≤ m) (hL : 1 ≤ L)
    (T : Tuple c n) (φ : Fin m ↪ Fin n) (g : Cell L → Fin m)
    (hg : Function.Surjective g) (hmatch : squareMatches T φ g) :
    (∃ r u : Perm m, IsPeriodicWitness T φ r u) ∨
    ∃ Q : Blocks m, admissible Q (fringe g) (excess Q) ∧ monoOn T φ Q ∧
      (1 ≤ fringe g ∨ 2 ≤ excess Q) := by sorry
end OpenProblems.QEDE018.WindowCount
