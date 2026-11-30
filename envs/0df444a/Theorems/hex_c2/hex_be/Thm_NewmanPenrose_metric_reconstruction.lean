-- Prove2me | Theorems.hex_c2.hex_be.Thm_NewmanPenrose_metric_reconstruction
-- name    : NewmanPenrose.metric_reconstruction
-- status  : Proved
-- author  : @LG
-- created : 2026-11-27T13:01:54.369595+00:00
-- url     : https://prove2.me/theorems/c2be348a-4b13-4700-a94f-4554cadf53f4
-- title:
--   Metric reconstruction from the null tetrad: g(u,v) = -ℓ(u)n(v) - n(u)ℓ(v) + m(u)m̄(v) + m̄(u)m(v) (goal)
-- statement:
--   Goal: the source's metric reconstruction formula - 'Here the indices can be raised and lowered by the global metric g_ab which in turn can be obtained via g_ab = -ell_a n_b - n_a ell_b + m_a mbar_b + mbar_a m_b'.  Formally, for all spacetime vectors u and v: minkC u v = -minkC(u,ell)*minkC(v,n) - minkC(u,n)*minkC(v,ell) + minkC(u,m)*minkC(v,mbar) + minkC(u,mbar)*minkC(v,m) - the metric is determined by the null tetrad.  Route: both sides are linear in v; the difference vanishes on the real frame {ell, n, x, y} by the Gram table; that frame is linearly independent and has four elements in a space of complex dimension four, so it spans; a vector in the span pairing to zero with every frame vector is zero.
-- source:
--   Wikipedia, Newman–Penrose formalism, https://en.wikipedia.org/wiki/Newman%E2%80%93Penrose_formalism (source of the quoted statements, reproduced verbatim in the definition file) ('g_ab = −ℓ_a n_b − n_a ℓ_b + m_a m̄_b + m̄_a m_b')

import Mathlib
import Definitions.hex_cd.hex_10.Def_NewmanPenrose

namespace NewmanPenrose

/-! Goal: the source's metric reconstruction formula — "Here the indices can
be raised and lowered by the global metric g_ab which in turn can be obtained
via g_ab = −ℓ_a n_b − n_a ℓ_b + m_a m̄_b + m̄_a m_b": for all spacetime vectors
u, v, the Minkowski form is computable from the four tetrad contractions.
Tractable route: both sides are linear in v (bilinearity lemmas); the
difference vanishes on the real frame {ℓ, n, x, y} by the Gram table
(`real_frame_pairings`); that frame is linearly independent
(`real_tetrad_linear_independent`) and has four elements in a space of
complex dimension four (`Module.finrank_fin_fun`), so it spans; a vector in
the span pairing to zero with each frame vector is zero by the same pairing
computation as in the independence theorem. -/

theorem metric_reconstruction (T : NewmanPenrose.NullTetrad) (u v : NewmanPenrose.Sp) :
    NewmanPenrose.minkC u v
      = -NewmanPenrose.minkC u T.l * NewmanPenrose.minkC v T.n
        - NewmanPenrose.minkC u T.n * NewmanPenrose.minkC v T.l
        + NewmanPenrose.minkC u T.m * NewmanPenrose.minkC v (NewmanPenrose.mbar T)
        + NewmanPenrose.minkC u (NewmanPenrose.mbar T) * NewmanPenrose.minkC v T.m := by
  sorry

end NewmanPenrose
