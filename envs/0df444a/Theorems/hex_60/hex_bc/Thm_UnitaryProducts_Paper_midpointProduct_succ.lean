-- Prove2me | Theorems.hex_60.hex_bc.Thm_UnitaryProducts_Paper_midpointProduct_succ
-- name    : UnitaryProducts.Paper.midpointProduct_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:22:12.65536+00:00
-- url     : https://prove2.me/theorems/60bc9950-8b9d-582d-aff6-2c9a3ed53cb8
-- title:
--   Paper: midpoint Product succ
-- statement:
--   The midpoint product (Definition 3.5) one factor at a time: on $t_0,\dots,t_{n+1}$ it is
--   $e^{-i(t_{n+1}-t_n)A(t_{n+1/2})}$, where $t_{n+1/2}=(t_n+t_{n+1})/2$, times the midpoint product on
--   $t_0,\dots,t_n$. With `midpointProduct_zero`, this is the explicit product of the paper.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/FineStepBounds.lean#L349-L370
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/FineStepBounds.lean#L349-L370

module
public import Definitions.hex_60.hex_9e.Def_UnitaryProducts_Paper_Preliminaries
public import Definitions.hex_fc.hex_d3.Def_UnitaryProducts_Paper_FineStepBounds
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ENNReal
open Complex Set MeasureTheory Filter
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
omit [NeZero d]

theorem UnitaryProducts.Paper.midpointProduct_succ (A : ℝ → 𝕄) (n : ℕ) (t : ℕ → ℝ) :
    midpointProduct A (n + 1) t =
      UnitaryProducts.evol (A ((t n + t (n + 1)) / 2)) (t (n + 1) - t n) *
        midpointProduct A n t := by sorry
