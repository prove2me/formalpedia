-- Prove2me | Theorems.hex_57.hex_76.Thm_ExactVacuumAtlas_Release02_pg_route_transport
-- name    : ExactVacuumAtlas.Release02.pg_route_transport
-- status  : Proved
-- author  : @He Wang
-- created : 2026-10-16T02:30:41.118789+00:00
-- url     : https://prove2.me/theorems/57766691-fd7b-45ad-a356-bb90154a4bba
-- title:
--   Painlevé–Gullstrand vacuum certificate, route 2: transport of the Eddington–Finkelstein certificate
-- statement:
--   For all real M, ε with M ≥ 0 and ε² = 1: VacuumCertificate (gPG M ε) (giPG M ε) domEF. domEF = {x : 0 < x 1 ∧ 0 < x 2 ∧ x 2 < π} = {r > 0, 0 < θ < π}; x 0 (time coordinate) and x 3 (φ) arbitrary. For M > 0 the points with r = 2M belong to domEF. gPG M ε in (T, r, θ, φ): g_TT = −(1 − 2M/r), g_Tr = g_rT = ε q, g_rr = 1, g_θθ = r², g_φφ = r² sin²θ, other entries 0, q = √(2M/r); candidate inverse giPG: ĝ^TT = −1, ĝ^Tr = ĝ^rT = ε q, ĝ^rr = 1 − 2M/r, ĝ^θθ = 1/r², ĝ^φφ = 1/(r² sin²θ), other entries 0 (bundle Atlas_Schwarzschild_PGDefs). VacuumCertificate g ĝ U (bundle Atlas_Core_Certificate, release I) is the conjunction of eight obligations: U open; U nonempty; g symmetric on U; ĝ(x)·g(x) = I on U; every component of g C^∞ on U; every component of ĝ C^∞ on U; at every x ∈ U an invertible E with Eᵀ g(x) E = diag(−1,1,1,1) (Lorentzian); and all 16 components Ric(g,ĝ)_{bd}(x) = 0 for x ∈ U. (Identical formal statement to pg_route_direct; different proof.)
-- source:
--   He Wang, Exact Vacuum Atlas II, local source snapshot (public Git repository not yet available), commit 11fb317259353b71a41d6daed466c495cffd7db4; Atlas/Release02/TransportMilestone.lean#L56-L59; SHA-256 e066de778216dc552a43e41e7967661796a78d9fd40c374cb701b56fdf9c42ae. Mathematical background: See mission/PHYSICS_BOUNDARY.md §A-F for registered definitions and literature references (Wald, Müller-Grave arXiv:0904.4184, Visser arXiv:0706.0622, Martel-Poisson gr-qc/0001069).

import Mathlib
import Definitions.hex_15.hex_f4.Def_Atlas_Controls_CylinderTables
import Definitions.hex_46.hex_94.Def_Atlas_Controls_Shear
import Definitions.hex_c9.hex_d5.Def_Atlas_Controls_ShearTables
import Definitions.hex_f5.hex_b6.Def_Atlas_Core_Basic
import Definitions.hex_ed.hex_34.Def_Atlas_Core_Certificate
import Definitions.hex_8d.hex_6d.Def_Atlas_Core_Lift
import Definitions.hex_a8.hex_1f.Def_Atlas_Core_Relation
import Definitions.hex_14.hex_ea.Def_Atlas_Isotropic_CartChart
import Definitions.hex_9e.hex_73.Def_Atlas_Isotropic_CartCover
import Definitions.hex_2f.hex_7b.Def_Atlas_Isotropic_CartMaps
import Definitions.hex_92.hex_83.Def_Atlas_Isotropic_Defs
import Definitions.hex_44.hex_22.Def_Atlas_Minkowski_Spherical
import Definitions.hex_2c.hex_77.Def_Atlas_Schwarzschild_Defs
import Definitions.hex_bf.hex_a9.Def_Atlas_Schwarzschild_Domain
import Definitions.hex_12.hex_75.Def_Atlas_Schwarzschild_PGCertParts
import Definitions.hex_a4.hex_4c.Def_Atlas_Schwarzschild_PGDefs
import Definitions.hex_69.hex_ee.Def_Atlas_Schwarzschild_PGRelation
import Definitions.hex_ff.hex_df.Def_Atlas_Transport_Connection
import Definitions.hex_15.hex_4c.Def_Atlas_Transport_Curvature
import Definitions.hex_82.hex_e0.Def_Atlas_Transport_MatrixCalc
open Real Matrix
open ExactVacuumAtlas ExactVacuumAtlas.Schwarzschild ExactVacuumAtlas.Controls

theorem ExactVacuumAtlas.Release02.pg_route_transport : ∀ M ε : ℝ, 0 ≤ M → ε ^ 2 = 1 →
    VacuumCertificate (PG.gPG M ε) (PG.giPG M ε) domEF := by sorry
