-- Prove2me | Theorems.hex_b9.hex_d9.Thm_NetworkEquilibriumCLS_LinearNash_maxcut_boolean_reduces
-- name    : NetworkEquilibriumCLS.LinearNash.maxcut_boolean_reduces
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T23:24:19.803931+00:00
-- url     : https://prove2.me/theorems/b9d94334-aba1-4cee-b31a-28594d1a1085
-- title:
--   Local-Max-Cut reduces to Boolean bilinear local search
-- statement:
--   Local-Max-Cut reduces in polynomial time to single-flip local minimisation of integer bilinear polynomials over $\{0,1\}^n$:
--
--   $$\textsc{Local-Max-Cut}\ \le_p\ \textsc{Boolean-Local-Min}.$$
--
--   Given natural weights $w_{qr}$ ($q<r$) of a graph on $n\ge1$ vertices, the instance map outputs the negative-cut polynomial of the proof of Lemma 3.2,
--   $$h(b)=-\sum_{q<r}w_{qr}\,(b_q+b_r-2b_qb_r)=\sum_q\beta_q b_q+\sum_{q<r}2w_{qr}\,b_qb_r,\qquad \beta_q=-\sum_{r\neq q}w_{\{q,r\}},$$
--   and the decoder returns the Boolean vector unchanged. Since $h(b)$ is minus the weight of the cut $b$, a vector is a single-flip local minimum of $h$ exactly when it is a locally maximal cut. For the degenerate graph with no vertices, the instance map outputs a fixed valid instance and the decoder returns the empty cut.
--
--   This is the final step of Lemma 3.2.
--
--   **Formalization Note** Cuts and Boolean vectors are bit lists `List.ofFn b`; both maps run in polynomial time on Cook's one-tape machines.
-- source:
--   Anagnostides, Panageas and Yan, The Complexity of Nash Equilibrium in Network Congestion and Coordination Games, STOC 2027 submission #653 (https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/653.pdf), proof of Lemma 3.2 (p.9), the polynomial h(b) = −Σ w_qr(b_q + b_r − 2 b_q b_r)

import Mathlib
import Definitions.hex_84.hex_8a.Def_NetworkEquilibriumCLS_LinearNash_LocalMaxCut

namespace NetworkEquilibriumCLS.LinearNash

theorem maxcut_boolean_reduces : SearchReduces maxcutSearch booleanSearch := by sorry

end NetworkEquilibriumCLS.LinearNash
