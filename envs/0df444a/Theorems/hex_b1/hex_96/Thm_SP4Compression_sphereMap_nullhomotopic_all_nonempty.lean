-- Prove2me | Theorems.hex_b1.hex_96.Thm_SP4Compression_sphereMap_nullhomotopic_all_nonempty
-- name    : SP4Compression.sphereMap_nullhomotopic_all_nonempty
-- status  : Proved
-- author  : @loader3229
-- created : 2026-12-12T13:54:34.656229+00:00
-- url     : https://prove2.me/theorems/b1965972-e8a6-5a81-ac82-0b5390a1dba4
-- title:
--   Cell-compressibility at every point implies all sphere maps are null-homotopic
-- statement:
--   Compressibility at every point makes every sphere map null-homotopic. Let $Y$ be a nonempty topological space such that for every $y \in Y$, every generalized $n$-loop at $y$ is homotopic relative to the cube boundary to the constant loop. Then for every $n$ and every continuous map $a : S^n \to Y$, there exists $z \in Y$ such that $a$ is homotopic to the constant map at $z$. The nonempty hypothesis is essential: for $n = 0$ the sphere is empty, so without a point of $Y$ the conclusion cannot hold.
-- source:
--   A. Hatcher, Algebraic Topology (2002), §4.1; Mathlib Topology/Homotopy/HomotopyGroup.

import Mathlib.Topology.Homotopy.HomotopyGroup
import Definitions.hex_1d.hex_86.Def_SP4Compression
import Definitions.hex_60.hex_38.Def_OAIQWUFI001

set_option autoImplicit false

universe v

namespace SP4Compression

/-- Compressibility at every point makes every sphere map null-homotopic.

Corrected version of `sphereMap_nullhomotopic_of_cellCompressible_all`: the
`Nonempty Y` hypothesis is added, since for `Y = ∅` and `n = 0` the original
statement was contradictory.  For `n = 0` the sphere is empty and the claim is
immediate; for `n = m + 1` it reduces to `sphereMap_posDim_nullhomotopic`. -/
theorem sphereMap_nullhomotopic_all_nonempty (Y : Type v) [TopologicalSpace Y]
    (hY : Nonempty Y) (hall : ∀ y : Y, CellCompressible Y y) :
    ∀ n (a : C(OAI.UniversalFInfinity.Cellular.Sphere n, Y)),
      ∃ z : Y, Nonempty (a.Homotopic (ContinuousMap.const _ z)) := by
  sorry

end SP4Compression
