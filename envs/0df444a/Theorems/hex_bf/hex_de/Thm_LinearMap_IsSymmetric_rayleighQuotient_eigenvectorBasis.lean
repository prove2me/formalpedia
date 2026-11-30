-- Prove2me | Theorems.hex_bf.hex_de.Thm_LinearMap_IsSymmetric_rayleighQuotient_eigenvectorBasis
-- name    : LinearMap.IsSymmetric.rayleighQuotient_eigenvectorBasis
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:12:11.455085+00:00
-- url     : https://prove2.me/theorems/bfdeaed0-3a8b-50fb-8c7e-078b4509946d
-- title:
--   Is Symmetric: rayleigh Quotient eigenvector Basis
-- statement:
--   Eigenvectors in the sorted orthonormal eigenbasis attain their eigenvalues as Rayleigh quotients.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L1142-L1148
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L1142-L1148

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
open LinearMap.IsSymmetric
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [FiniteDimensional 𝕜 E] {T : E →ₗ[𝕜] E}
local notation "⟪" x ", " y "⟫" => inner 𝕜 x y

theorem LinearMap.IsSymmetric.rayleighQuotient_eigenvectorBasis {n : ℕ} (hT : T.IsSymmetric)
    (hn : Module.finrank 𝕜 E = n) (i : Fin n) :
    LinearMap.rayleighQuotient T (hT.eigenvectorBasis hn i) =
      hT.eigenvalues hn i := by sorry
