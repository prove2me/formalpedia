-- Prove2me | Theorems.hex_b0.hex_9a.Thm_UnitaryProducts_Paper_UnitStepsProse_ad_power_eigenbasis_entry
-- name    : UnitaryProducts.Paper.UnitStepsProse.ad_power_eigenbasis_entry
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:08:15.776812+00:00
-- url     : https://prove2.me/theorems/b09aa554-2397-55e0-a454-dbb0ecf484b2
-- title:
--   Unit Steps Prose: ad power eigenbasis entry
-- statement:
--   Section 4, the display preceding (ps-norm): every commutator power acts by the power
--   of the eigenvalue difference in the chosen eigenbasis.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/FrameMultiplier.lean#L95-L115
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/FrameMultiplier.lean#L95-L115

module
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_d7.hex_e6.Def_UnitaryProducts_Corrector_FrameMultiplier
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator
open Real
noncomputable section
open UnitaryProducts
open UnitaryProducts.Corrector Complex Matrix Set
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse

theorem UnitaryProducts.Paper.UnitStepsProse.ad_power_eigenbasis_entry (Ω : 𝕄) (hΩ : Ω.IsHermitian) (D : 𝕄)
    (n : ℕ) (p q : Fin d) :
    let U : 𝕄 := hΩ.eigenvectorUnitary
    (star U * ((adL Ω) ^ n) D * U) p q =
      ((hΩ.eigenvalues p - hΩ.eigenvalues q : ℝ) : ℂ) ^ n * (star U * D * U) p q := by sorry
