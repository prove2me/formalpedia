-- Prove2me | Theorems.hex_80.hex_d7.Thm_Heilbronn_Giraudin_giraudin_bound
-- name    : Heilbronn.Giraudin.giraudin_bound
-- status  : Proved
-- author  : @Max Petersen
-- created : 2026-12-13T20:19:30.656224+00:00
-- url     : https://prove2.me/theorems/80d729ff-d647-5c01-869c-0fbdab069ddf
-- title:
--   Heilbronn triangles: concrete saving 4/619519
-- statement:
--   For every sufficiently large $n$ there are exactly $n$ points in the unit square whose triangles all have area at least $c\,n^{-2+4/619519}$ for some $c>0$: a concrete saving just below the limit $4/619517$ of the six-level digit design. Corollary of the family theorem for every $\eta<4/619517$. mvp593/math heilbronn-triangle.
-- source:
--   mvp593/math heilbronn-triangle/Submission/GiraudinFamily.lean theorem Heilbronn.Giraudin.giraudin_bound_of_lt (Apache-2.0). Retargeted v4.34.1 -> v4.33.1 minimal drift fixes; supporting modules published as Definitions.Def_Heil*.

import Definitions.hex_ef.hex_f3.Def_HeilGiraudinConfiguration
import Definitions.hex_e6.hex_0e.Def_HeilGiraudinCardinality
import Definitions.hex_7a.hex_3d.Def_HeilInterpolation
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace Heilbronn.Giraudin

theorem giraudin_bound : BigOSpeedrun.HeilbronnTriangle.Bound ((4 : ℚ) / 619519) := by sorry

end Heilbronn.Giraudin
