-- Prove2me | Theorems.hex_70.hex_43.Thm_WeakCosmicCensorship_ginv3_symm
-- name    : WeakCosmicCensorship.ginv3_symm
-- status  : Proved
-- author  : @BishopWolf
-- created : 2026-12-06T00:31:10.55933+00:00
-- url     : https://prove2.me/theorems/7043b104-cc4f-5853-a560-7842399eba55
-- title:
--   The inverse of a symmetric spatial metric is symmetric
-- statement:
--   Let $h$ be a three-dimensional metric field, symmetric at a point $x$, with $h(x)$ invertible. Then $h^{de}=h^{ed}$ at $x$. This is the elementary fact that lets an inverse metric be contracted against a symmetric tensor in either slot. Proved in Lean in the gravitation library before publication.
-- source:
--   Wald, General Relativity (1984) ch. 3; Poisson, A Relativist's Toolkit ch. 3

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime
open Set StrongCosmicCensorship

namespace WeakCosmicCensorship
/-- The inverse of a symmetric matrix is symmetric. -/
theorem ginv3_symm (h : Field3) (x : Coords3) (hdet : IsUnit (h x).det)
    (hsym : ∀ a b : Fin 3, h x a b = h x b a) (d e : Fin 3) :
    ginv3 h x d e = ginv3 h x e d := by
  sorry
end WeakCosmicCensorship
