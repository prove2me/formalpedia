-- Prove2me | Theorems.hex_a3.hex_d9.Thm_BddSupp_hasFDerivAt_logPot
-- name    : BddSupp.hasFDerivAt_logPot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:13:05.45813+00:00
-- url     : https://prove2.me/theorems/a3d94af2-b0be-554d-beaa-2371bbe685e0
-- title:
--   Bdd Supp: has FDeriv At log Pot
-- statement:
--   **Derivative of the logarithmic potential.**
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5429-L5434
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5429-L5434

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped InnerProductSpace
open BddSupp
variable {f : ℂ → ℝ} {M ρ : ℝ}

theorem BddSupp.hasFDerivAt_logPot (hf : BddSupp f M ρ) (w : ℂ) :
    HasFDerivAt (logPot f) (gradPot f w) w := by sorry
