-- Prove2me | Theorems.hex_8b.hex_d2.Thm_inner_toDual_symm_eq_self
-- name    : inner_toDual_symm_eq_self
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:36:22.946357+00:00
-- url     : https://prove2.me/theorems/8bd222ef-43ca-4df8-89af-91d8dc432a34
-- title:
--   inner to Dual symm eq self
-- statement:
--   The source theorem `inner_toDual_symm_eq_self` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/LinearAlgebra.lean#L71-L74

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.Matrix.PosDef



section mkContinuous₂

namespace LinearMap

variable {E F G 𝕜 : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedAddCommGroup G] [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] [NormedSpace 𝕜 G] [FiniteDimensional 𝕜 E]
    [FiniteDimensional 𝕜 F] (f : E →ₗ[𝕜] F →ₗ[𝕜] G)

end LinearMap

end mkContinuous₂



open scoped InnerProductSpace

@[simp]
theorem inner_toDual_symm_eq_self {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] (L : StrongDual 𝕜 E) :
  inner 𝕜 ((InnerProductSpace.toDual 𝕜 E).symm L) = L := by sorry
