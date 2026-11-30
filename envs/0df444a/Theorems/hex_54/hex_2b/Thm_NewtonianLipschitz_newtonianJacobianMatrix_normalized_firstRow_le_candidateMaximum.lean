-- Prove2me | Theorems.hex_54.hex_2b.Thm_NewtonianLipschitz_newtonianJacobianMatrix_normalized_firstRow_le_candidateMaximum
-- name    : NewtonianLipschitz.newtonianJacobianMatrix_normalized_firstRow_le_candidateMaximum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-21T03:25:59.123259+00:00
-- url     : https://prove2.me/theorems/542beddf-056b-4e48-93c8-226dcc6e0973
-- title:
--   Newtonian Lipschitz: newtonian Jacobian Matrix normalized first Row le candidate Maximum
-- statement:
--   The first absolute-row sum of the actual Newtonian Jacobian,
--   at the normalized positive-octant point, is bounded by the exact
--   scalar maximum times the gravitational parameter.
--
--   Source: https://github.com/alexodas/NewtonianLipschitzOptimality/blob/74f12a8510a4b0087b56f2b309e6ad99fbd26420/NewtonianLipschitz/NormalizedSharpBound.lean#L51-L84
-- source:
--   https://github.com/alexodas/NewtonianLipschitzOptimality/blob/74f12a8510a4b0087b56f2b309e6ad99fbd26420/NewtonianLipschitz/NormalizedSharpBound.lean#L51-L84

module
public import Definitions.hex_e7.hex_e8.Def_NewtonianLipschitz_JacobianMatrix
public import Definitions.hex_37.hex_ab.Def_NewtonianLipschitz_ScalarMaximum
public import Definitions.hex_f0.hex_b3.Def_NewtonianLipschitz_NormalizedSharpBound
set_option autoImplicit true
@[expose] public section
public section
open NewtonianLipschitz

theorem NewtonianLipschitz.newtonianJacobianMatrix_normalized_firstRow_le_candidateMaximum
    (μ u v : ℝ) (hμ : 0 ≤ μ)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    (∑ j : Fin 3,
      |newtonianJacobianMatrix μ (normalizedVector u v) 0 j|) ≤
      μ * candidateMaximum := by sorry
