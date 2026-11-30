-- Prove2me | Theorems.hex_70.hex_87.Thm_ContiguousCake597_Approximate_eol_reduces_threshold
-- name    : ContiguousCake597.Approximate.eol_reduces_threshold
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:25:51.494808+00:00
-- url     : https://prove2.me/theorems/708775b8-5b32-48c9-8790-cea5afb7de4f
-- title:
--   End-of-Line reduces to 1/12-threshold games
-- statement:
--   End-of-Line reduces, by a polynomial-time search reduction, to finding a $\tfrac1{12}$-approximate equilibrium (a $\kappa$-threshold solution with $\kappa=\tfrac1{12}$) of a threshold game whose vertices have indegree and outdegree at most two:
--   $$\textsc{End-of-Line}\ \le_p\ \tfrac1{12}\text{-ThresholdGameNE (degrees}\le2).$$
--
--   This is the hardness half of Theorem 4 of the paper (Deligkas, Fearnley, Hollender and Melissourgos 2024, Theorem 4.23) at $\delta=1/12$, the value used in §3: the problem is PPAD-hard for every constant $0\le\delta<1/6$, even with both degrees at most two.
--
--   **Formalization Note** The threshold problem is the public `HZTractability.ThresholdDeg2` at $\kappa=1/12$; it follows from the existing target `HZTractability.threshold_ppad_complete` together with the totality of End-of-Line.
-- source:
--   Kawase, Roy, Sanpui, PPAD-Completeness of Contiguous Envy-Free Cake Cutting with Additive Valuations, STOC 2027 submission #597 (October 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/597.pdf, Theorem 4, printed p.5 (citing [DFHM24, Theorem 4.23]), used at δ = 1/12 in §3, printed p.5

import Definitions.hex_7b.hex_8d.Def_QuasiStrictNE_EndOfLine
import Definitions.hex_c2.hex_67.Def_CardinalMatching_SearchReduces
import Definitions.hex_b7.hex_78.Def_HZTractability_ThresholdDeg2

namespace ContiguousCake597.Approximate

theorem eol_reduces_threshold :
    CardinalMatching.SearchReduces QuasiStrictNE.EndOfLine
      (HZTractability.ThresholdDeg2 (1/12)) := by sorry

end ContiguousCake597.Approximate
