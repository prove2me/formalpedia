-- Prove2me | Theorems.hex_93.hex_5b.Thm_SPGT_S9D_overshadowed_K4
-- name    : SPGT.S9D.overshadowed_K4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:49:53.945781+00:00
-- url     : https://prove2.me/theorems/935b79c3-1a5a-4ef0-be84-71aad039234d
-- title:
--   Overshadowed $K_4$ appearances: rung form implies subdivision form
-- statement:
--   Let $G$ be a graph and let $L(H)$ be an appearance of $K_4$ in $G$, given by its rungs: for each edge $uv$ of $K_4$, $R_{uv}$ is the induced path of $G$ formed by the edges of the branch $B_{uv}$ of $H$, listed from the end at $u$. Suppose the appearance is overshadowed, that is, some branch $B_{c_1c_2}$ has odd length at least $3$ and some vertex $y$ of $G$ is nonadjacent to at most one vertex of $\delta_H(c_1)$ and to at most one vertex of $\delta_H(c_2)$. Then there is an overshadowed appearance of $K_4$ in $G$ in the sense of the mission's line-graph vocabulary: a bipartite subdivision $H'$ of $K_4$ on a finite vertex set together with an induced embedding $L(H')\hookrightarrow G$ having an odd branch of length at least $3$ whose ends $b_1,b_2$ satisfy the same condition.
--
--   This translates the rung-list form of "overshadowed appearance" (CRST p. 85) into the subdivision-and-embedding form used in the statements of 8.4 and 9.3. In the proof of 9.3 it is used to exclude outcomes of 5.8 and 6.1.
--
--   **Formalization Note** The hypothesis is stated in the encoding of the definition `SPGT_LineGraph` (`IsAppearance`, `IsOvershadowed`: a branch of length $k$ is a rung list with $k$ vertices, and $\delta_H(c)$ is the set of first vertices of the rungs at $c$). The conclusion is `HasOvershadowedAppearance` from the definition `StrongPerfectGraph_LineGraph_IsOvershadowed`.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, p. 75 (appearances) and p. 85 (overshadowed appearances)

import Mathlib
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_a5.hex_3a.Def_StrongPerfectGraph_LineGraph_IsOvershadowed

namespace SPGT.S9D

theorem overshadowed_K4 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (R : Fin 4 → Fin 4 → List V) (hR : SPGT.IsAppearance (⊤ : SimpleGraph (Fin 4)) G R)
    (ho : SPGT.IsOvershadowed (⊤ : SimpleGraph (Fin 4)) G R) :
    StrongPerfectGraph.LineGraph.HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) G := by sorry

end SPGT.S9D
