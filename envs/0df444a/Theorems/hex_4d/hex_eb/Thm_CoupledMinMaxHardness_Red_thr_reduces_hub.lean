-- Prove2me | Theorems.hex_4d.hex_eb.Thm_CoupledMinMaxHardness_Red_thr_reduces_hub
-- name    : CoupledMinMaxHardness.Red.thr_reduces_hub
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T03:33:38.757381+00:00
-- url     : https://prove2.me/theorems/4debee6b-a1ed-57bd-b357-c24f9d3bc981
-- title:
--   Threshold games reduce to the LinVI hub
-- statement:
--   Finding a $\kappa$-threshold solution of a threshold game whose graph has in- and outdegrees at most two, with $\kappa = 1/12$, reduces in polynomial time to the LinVI hub.
--
--   Given the adjacency matrix $A \in \{0,1\}^{n\times n}$ ($A_{uv}=1$ iff $u\to v$), the reduction outputs the LinVI instance with $d=n$,
--
--   $$
--   D_{vu} = \tfrac12 A_{uv}, \qquad c_v = -\tfrac14,
--   $$
--
--   so that $(Dz+c)_v = \tfrac12\big(\sum_{u\to v} z_u - \tfrac12\big)$. Degrees at most two give $\|D\|_1,\|D\|_\infty\le 1$. A point $z$ with $(Dz+c)_v(t-z_v)\ge -1/288$ for all $v$ and $t\in[0,1]$ is a $1/12$-threshold solution, since $1/288 = \kappa^2/2$.
--
--   Together with the published reduction from End-of-the-Line to these threshold games, this makes the hub PPAD-hard (the hardness part of Theorem 3.4).
--
--   **Formalization Note** Search problems, reductions and PPAD are the published `TetrisHard.Rows.SearchProblem`, `CardinalMatching.SearchReduces` and `QuasiStrictNE.PPAD`; `linVIHub` is the published hub problem (LinVI at accuracy $1/288$ against single-coordinate deviations with $\|D\|_1,\|D\|_\infty\le 1$, $d\ge1$).
-- source:
--   Bernasconi, Castiglioni, Celli, Farina, Improved Hardness Results for Min-Max Optimization with Coupled Constraints, arXiv:2411.03248v3, Theorem 3.4, hardness part, pp. 44-45 (there from polymatrix games; here from threshold games, a special case)

import Mathlib
import Definitions.hex_c2.hex_67.Def_CardinalMatching_SearchReduces
import Definitions.hex_88.hex_b4.Def_CoupledMinMaxHardness_Complexity
import Definitions.hex_62.hex_00.Def_CoupledMinMaxHardness_Problems
import Definitions.hex_8f.hex_d2.Def_CoupledMinMaxHardness_Hub
import Definitions.hex_b7.hex_78.Def_HZTractability_ThresholdDeg2

set_option autoImplicit false

open scoped Matrix

namespace CoupledMinMaxHardness.Red

/-- Threshold games with in- and outdegrees at most two and `κ = 1/12` reduce to the LinVI hub
(`D = Aᵀ/2`, `c = −1/4`, `ρ∗ = κ²/2 = 1/288`). -/
theorem thr_reduces_hub :
    CardinalMatching.SearchReduces (HZTractability.ThresholdDeg2 (1 / 12)) linVIHub := by sorry

end CoupledMinMaxHardness.Red
