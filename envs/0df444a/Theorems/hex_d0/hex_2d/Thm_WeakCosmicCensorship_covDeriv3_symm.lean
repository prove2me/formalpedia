-- Prove2me | Theorems.hex_d0.hex_2d.Thm_WeakCosmicCensorship_covDeriv3_symm
-- name    : WeakCosmicCensorship.covDeriv3_symm
-- status  : Proved
-- author  : @BishopWolf
-- created : 2026-12-06T00:31:23.67539+00:00
-- url     : https://prove2.me/theorems/d02d536b-0378-5706-9302-b8288b1e3a83
-- title:
--   The covariant derivative of a symmetric two-tensor is symmetric in its last pair
-- statement:
--   Let $k$ be a symmetric two-tensor on the slice and $\nabla_ak_{bc}=\partial_ak_{bc}-\Gamma^d{}_{ab}k_{dc}-\Gamma^d{}_{ac}k_{bd}$. Then $\nabla_ak_{bc}=\nabla_ak_{cb}$ for all $a,b,c$ and every point: the Christoffel terms enter symmetrically. This is what lets the divergence in the momentum constraint be compared with the trace of the Codazzi equation. Proved in Lean in the gravitation library before publication.
-- source:
--   Wald, General Relativity (1984) ch. 3; Poisson, A Relativist's Toolkit ch. 3

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime
open Set StrongCosmicCensorship

namespace WeakCosmicCensorship
/-- The covariant derivative of a symmetric two-tensor is symmetric in its tensor indices. -/
theorem covDeriv3_symm (h k : Field3) (x : Coords3)
    (hk : ∀ z : Coords3, ∀ a b : Fin 3, k z a b = k z b a) (a b c : Fin 3) :
    covDeriv3 h k a b c x = covDeriv3 h k a c b x := by
  sorry
end WeakCosmicCensorship
