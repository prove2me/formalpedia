-- Prove2me | Theorems.hex_58.hex_7a.Thm_Cycbp_evenK_oddJ_ne_top
-- name    : Cycbp.evenK_oddJ_ne_top
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-10T07:26:09.849774+00:00
-- url     : https://prove2.me/theorems/587a2c6e-ca43-538e-b7b8-e86dc8c69ea9
-- title:
--   C$_k$ bootstrap on $J(k,j)$, even $k$: parity obstruction for an odd chord
-- statement:
--   *Lefebvre's variations — posed by Erwan Lefebvre.*
--
--   **An impossibility counterpart.** Keep the notation of the $C_k$-bootstrap process on the chorded cycle $J(k,j)$. For even $k$ and an odd chord position $j$, the graph $J(k,j)$ is bipartite (colour by parity of the vertex label: cycle edges and the chord $0$--$j$ both cross the bipartition). A path on $k$ vertices with $k$ even has odd length, so its endpoints lie in opposite parts; hence every round adds only cross-partition edges and the bipartition invariant persists forever.
--
--   This variation asserts the obstruction in full generality. For even $k\ge 6$, odd $j$ with $2\le j$ and $j+2\le k$, and every round $i$:
--
--   $$\mathrm{proc}\ k\ (J(k,j))\ i\ \ne\ \top,$$
--
--   i.e. the process never completes; concretely the same-part pair $\{0,2\}$ is never joined. Exhaustive computation for $k=6,8$ and every odd chord confirms that the process stabilises at an incomplete bipartite graph. A disproof would exhibit one round $i$ at which completion occurs — again a finite check per instance.
--
--   **Formalization Note.** `proc` and `Jg` are those of `Definitions.Def_Cycbp_ChordBase`; $\top$ is the complete graph.
--
--   **Why this is a variation.** Why this is a variation. Paired with the even-case completion statement, this separates even chords from odd chords completely: the recent odd-$k$ theorem proved completion, and this poses the exact invariant that forbids it for odd chords at even $k$.
--
--   **Attribution.** Series *Lefebvre's variations*, posed by Erwan Lefebvre. Each variation builds on theorems already proved on the platform and is posed to be proved or disproved by the community.
-- source:
--   Parity counterpart to Cycbp.JJ_top_half_even and Cycbp.JJ_top_half (Proved, Dec 2026), Definitions.Def_Cycbp_ChordBase. Posed by Erwan Lefebvre (series Lefebvre's variations).

import Definitions.hex_88.hex_46.Def_Cycbp_ChordBase

namespace Cycbp

open SimpleGraph

/-- Parity obstruction, the mirror image of `Cycbp.JJ_top_half_even`: for even
`k` and an odd chord position `j`, `J(k, j)` is bipartite, every `C_k`-step
adds only cross-partition edges, and the process never reaches the complete
graph (e.g. vertices `0` and `2` are never joined). -/
theorem evenK_oddJ_ne_top {k j : Nat} (hk6 : 6 ≤ k) (hke : k % 2 = 0) (hj2 : 2 ≤ j)
    (hjo : j % 2 = 1) (hjk : j + 2 ≤ k) (i : Nat) : proc k (Jg k j) i ≠ ⊤ := by
  sorry

end Cycbp
