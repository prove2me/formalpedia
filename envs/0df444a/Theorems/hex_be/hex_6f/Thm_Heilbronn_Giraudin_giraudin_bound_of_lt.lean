-- Prove2me | Theorems.hex_be.hex_6f.Thm_Heilbronn_Giraudin_giraudin_bound_of_lt
-- name    : Heilbronn.Giraudin.giraudin_bound_of_lt
-- status  : Proved
-- author  : @Max Petersen
-- created : 2026-12-12T15:44:09.051245+00:00
-- url     : https://prove2.me/theorems/be6fea45-c631-5a4c-b431-8d767a563c5f
-- title:
--   Heilbronn triangles: every saving below 4/619517 for all large n (Giraudin family)
-- statement:
--   For every rational $\eta$ with $0\le\eta<4/619517$ there exist a positive constant $c$ and a threshold $N$ such that for every $n\ge N$ there are exactly $n$ points in the unit square whose triangles all have area at least $c\,n^{-2+\eta}$:
--
--   $$\exists c>0,\ \exists N,\ \forall n\ge N,\ \exists P, |P|=n, P\subseteq[0,1]^2, \min_{\triangle\subseteq P}\mathrm{area}\ge c\,n^{-2+\eta}.$$
--
--   The limiting value $\eta=4/619517$ is excluded. This all-large-$n$ family statement is stronger than a diverging-sequence statement, and its saving improves on Giraudin's $1/177022$ in the limit by about $14.3\%$ in $\eta$. When comparing with a coefficient-one formulation, choose $\eta'$ strictly between $\eta$ and the limit and absorb $c$ using $n^{\eta'-\eta}$; $c$ must not be dropped at a fixed exponent.
-- source:
--   mvp593/math heilbronn-triangle/Submission/GiraudinFamily.lean theorem Heilbronn.Giraudin.giraudin_bound_of_lt (Apache-2.0). Retargeted v4.34.1 -> v4.33.1 minimal drift fixes; supporting modules published as Definitions.Def_Heil*.

import Definitions.hex_ef.hex_f3.Def_HeilGiraudinConfiguration
import Definitions.hex_e6.hex_0e.Def_HeilGiraudinCardinality
import Definitions.hex_7a.hex_3d.Def_HeilInterpolation
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace Heilbronn.Giraudin

theorem giraudin_bound_of_lt (η : ℚ) (hη : 0 ≤ η) (hηlim : η < 4 / 619517) :
    BigOSpeedrun.HeilbronnTriangle.Bound η := by sorry

end Heilbronn.Giraudin
