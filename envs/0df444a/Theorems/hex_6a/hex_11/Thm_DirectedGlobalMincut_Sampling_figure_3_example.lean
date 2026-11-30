-- Prove2me | Theorems.hex_6a.hex_11.Thm_DirectedGlobalMincut_Sampling_figure_3_example
-- name    : DirectedGlobalMincut.Sampling.figure_3_example
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T01:08:24.692253+00:00
-- url     : https://prove2.me/theorems/6a11c5f1-851d-54e1-9531-05a6f23682af
-- title:
--   Figure 3: a perfect matching in $H_{R,T}$ and Hall's condition for $F=\{f_3,f_4\}$
-- statement:
--   This is the worked example of Figure 3: a perfect matching in $H_{R,T}$, and Hall's condition for one set $F$.
--
--   Label the vertices $r,a,b,c,d$ as $0,1,2,3,4$ and the arcs as follows:
--
--   | index | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
--   |---|---|---|---|---|---|---|---|---|
--   | arc | $f_1=(r,a)$ | $f_2=(b,c)$ | $f_3=(a,b)$ | $f_4=(c,d)$ | $e_1=(r,a)$ | $e_2=(b,d)$ | $e_3=(r,b)$ | $e_4=(d,c)$ |
--
--   Then
--
--   1. $T=\{f_1,f_2,f_3,f_4\}$, the path $r\to a\to b\to c\to d$, and $R=\{e_1,e_2,e_3,e_4\}$ are spanning $r$-arborescences;
--   2. $f_i\in P_T(e_i)$ for $i=1,\dots,4$, so $e_i\mapsto f_i$ is a perfect matching of $H_{R,T}$;
--   3. for $F=\{f_3,f_4\}$, the in-neighbourhood of $F$ in $H_{R,T}$ is
--   $$N(F)=\{e\in R: P_T(e)\cap F\neq\emptyset\}=\{e_2,e_3,e_4\},$$
--   so $|N(F)|=3\ge2=|F|$.
--
--   Deleting $F$ from $T$ leaves the components $\{r,a\}$, $\{b,c\}$ and $\{d\}$, and $N(F)$ consists exactly of the arcs of $R$ crossing between them, as the figure illustrates.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Figure 3 (p. 8) and the proof of Claim 4.2 (p. 7): T is the path r-a-b-c-d with f1=(r,a), f3=(a,b), f2=(b,c), f4=(c,d); R = {e1=(r,a), e3=(r,b), e2=(b,d), e4=(d,c)}; the matching e_i -> f_i is perfect in H_{R,T}; for F = {f3,f4}, N(F) = {e2,e3,e4}; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem figure_3_example : ∃ G : Graph 5 8,
    G.tail = ![0, 2, 1, 3, 0, 2, 0, 4] ∧ G.head = ![1, 3, 2, 4, 1, 4, 2, 3] ∧ G.arcs = Finset.univ ∧
    IsTree G 0 {0, 1, 2, 3} ∧ IsTree G 0 {4, 5, 6, 7} ∧
    (0 : Fin 8) ∈ pathEdges G {0, 1, 2, 3} 4 ∧ (1 : Fin 8) ∈ pathEdges G {0, 1, 2, 3} 5 ∧
    (2 : Fin 8) ∈ pathEdges G {0, 1, 2, 3} 6 ∧ (3 : Fin 8) ∈ pathEdges G {0, 1, 2, 3} 7 ∧
    ({4, 5, 6, 7} : Finset (Fin 8)).filter
        (fun e => ∃ f ∈ ({2, 3} : Finset (Fin 8)), f ∈ pathEdges G {0, 1, 2, 3} e) = {5, 6, 7} := by sorry

end DirectedGlobalMincut.Sampling
