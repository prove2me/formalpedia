-- Prove2me | Theorems.hex_be.hex_06.Thm_UnitaryProducts_ProjectionGeometry_directed_le_of_orthogonal_inf_eq_bot
-- name    : UnitaryProducts.ProjectionGeometry.directed_le_of_orthogonal_inf_eq_bot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:15:16.091074+00:00
-- url     : https://prove2.me/theorems/be06e170-5284-5c9e-8309-a2fa47c0d36c
-- title:
--   Projection Geometry: directed le of orthogonal inf eq bot
-- statement:
--   If $U^\perp \cap V = 0$, then $\|P_{U^\perp} P_V\| \le \|P_{V^\perp} P_U\|$: the reverse
--   directed distance between the subspaces is at most the forward one.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/ProjectionGeometry.lean#L41-L153
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/ProjectionGeometry.lean#L41-L153

module
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
public import Definitions.hex_63.hex_64.Def_UnitaryProducts_Spectral_ProjectionGeometry
set_option autoImplicit true
@[expose] public section
public section
open scoped InnerProductSpace Matrix.Norms.L2Operator
open UnitaryProducts
open UnitaryProducts.ProjectionGeometry
variable {𝕜 E : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

theorem UnitaryProducts.ProjectionGeometry.directed_le_of_orthogonal_inf_eq_bot (U V : Submodule 𝕜 E)
    [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] (h : (U.orthogonal) ⊓ V = ⊥) :
    ‖(U.orthogonal).starProjection ∘L V.starProjection‖ ≤ ‖(V.orthogonal).starProjection ∘L
      U.starProjection‖ := by sorry
