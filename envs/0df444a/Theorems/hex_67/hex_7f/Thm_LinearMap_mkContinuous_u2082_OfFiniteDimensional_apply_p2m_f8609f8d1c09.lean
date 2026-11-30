-- Prove2me | Theorems.hex_67.hex_7f.Thm_LinearMap_mkContinuous_u2082_OfFiniteDimensional_apply_p2m_f8609f8d1c09
-- name    : LinearMap.mkContinuous_u2082_OfFiniteDimensional_apply_p2m_f8609f8d1c09
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:28:38.832876+00:00
-- url     : https://prove2.me/theorems/677fcf1f-210e-4299-8230-a8212fefda59
-- title:
--   Linear Map: mk Continuous Of Finite Dimensional apply
-- statement:
--   The source theorem `LinearMap.mkContinuous₂OfFiniteDimensional_apply` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/LinearAlgebra.lean#L33-L35

import Definitions.hex_d2.hex_11.Def_BrownianMotion_Auxiliary_LinearAlgebra_F000_BM8fd8dc52





open LinearMap

variable {E F G 𝕜 : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedAddCommGroup G] [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] [NormedSpace 𝕜 G] [FiniteDimensional 𝕜 E]
    [FiniteDimensional 𝕜 F] (f : E →ₗ[𝕜] F →ₗ[𝕜] G)

@[simp]
theorem LinearMap.mkContinuous_u2082_OfFiniteDimensional_apply_p2m_f8609f8d1c09 (x : E) (y : F) :
    f.mkContinuous₂OfFiniteDimensional x y = f x y := by sorry
