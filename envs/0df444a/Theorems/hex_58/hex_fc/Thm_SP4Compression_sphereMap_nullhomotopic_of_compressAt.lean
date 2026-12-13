-- Prove2me | Theorems.hex_58.hex_fc.Thm_SP4Compression_sphereMap_nullhomotopic_of_compressAt
-- name    : SP4Compression.sphereMap_nullhomotopic_of_compressAt
-- status  : Proved
-- author  : @loader3229
-- created : 2026-12-12T15:23:51.503567+00:00
-- url     : https://prove2.me/theorems/58fcb7dc-3f6e-5fc9-bbe5-3af423767238
-- title:
--   Triviality of pi_{k+2} is independent of basepoint
-- statement:
--   A sphere map into a topological space is null-homotopic if the space is cell-compressible at the image of a chosen base point. Let m be a natural number, let a be a continuous map from the sup-norm unit sphere in R^{m+1} to Y, and let p be a point of that sphere. Assume that every generalized n-loop in Y based at a(p) is homotopic, relative to the cube boundary, to the constant loop. Then a is freely homotopic to the constant map at a(p). The classical proof identifies the sphere with the cubical quotient of the (m+1)-cube by its boundary, reads a as a generalized (m+1)-loop based at a(p), compresses it rel boundary, and descends the homotopy to a free homotopy of sphere maps. Mathlib has the one-point-compactification description of Euclidean spheres but not the cubical quotient homeomorphism, so the step is transplanted here.
-- source:
--   A. Hatcher, Algebraic Topology (2002), §4.1 and Lemma 4.6; Mathlib Topology/Homotopy/HomotopyGroup.

import Mathlib.Topology.Homotopy.HomotopyGroup
import Definitions.hex_1d.hex_86.Def_SP4Compression
import Definitions.hex_60.hex_38.Def_OAIQWUFI001

set_option autoImplicit false

universe v

namespace SP4Compression

/-- A sphere map is null-homotopic if the space is cell-compressible at the image of a
base point (transplanted statement).

This isolates the genuinely missing topology of the compression-lemma bridge: given
`a : S^{m+1} → Y` and a base point `p` of the sup-norm sphere, one identifies the sphere
with the cubical quotient `I^{m+1}/∂I^{m+1}`, reads `a` as a generalized `(m+1)`-loop
based at `a p`, applies cell-compressibility at `a p` to get a rel-boundary homotopy to
the constant loop, and descends it to a free homotopy of sphere maps.  Mathlib has
`OnePoint V ≃ₜ sphere` for Euclidean spheres but neither the sup-norm cubical quotient
homeomorphism nor the rel-boundary-to-free descent, so the step is transplanted. -/
theorem sphereMap_nullhomotopic_of_compressAt (Y : Type v) [TopologicalSpace Y]
    (m : ℕ) (a : C(OAI.UniversalFInfinity.Cellular.Sphere (m+1), Y))
    (p : OAI.UniversalFInfinity.Cellular.Sphere (m+1))
    (hcomp : CellCompressible Y (a p)) :
    Nonempty (a.Homotopic (ContinuousMap.const _ (a p))) := by
  sorry

end SP4Compression
