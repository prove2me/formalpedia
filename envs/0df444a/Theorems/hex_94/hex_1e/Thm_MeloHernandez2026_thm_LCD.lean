-- Prove2me | Theorems.hex_94.hex_1e.Thm_MeloHernandez2026_thm_LCD
-- name    : MeloHernandez2026.thm_LCD
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T09:30:54.285667+00:00
-- url     : https://prove2.me/theorems/941e255c-a415-57a3-b62d-775731e90eb0
-- title:
--   Theorem 2: a group code C of RG is LCD if and only if C = RGe for a self-adjoint idempotent e
-- statement:
--   For a commutative ring R and a finite group G, with the classical involution and inner product on RG, a left ideal C of RG satisfies RG = C (+) C-perp if and only if C = RGe with e^2 = e = e*.
-- source:
--   F. D. de Melo-Hernández, C. A. Hernández-Melo and J. A. Dias de Mattos, On orthogonal complement ideals in involutive inner product algebras and applications to LCD group codes, arXiv:2612.26599 (2026), Theorem 2 (thm LCD4)

import Definitions.hex_af.hex_05.Def_MeloHernandez2026_Defs
import Mathlib

namespace MeloHernandez2026

open MonoidAlgebra

theorem thm_LCD {R G : Type*} [CommRing R] [Group G] [Fintype G]
    (C : Submodule (MonoidAlgebra R G) (MonoidAlgebra R G)) :
    IsDirectSum (C : Set (MonoidAlgebra R G)) (perp (gInner R G) (C : Set (MonoidAlgebra R G))) ↔
      ∃ e : MonoidAlgebra R G, e * e = e ∧ gStar e = e ∧ (C : Set (MonoidAlgebra R G)) = leftMul e := by
  sorry

end MeloHernandez2026
