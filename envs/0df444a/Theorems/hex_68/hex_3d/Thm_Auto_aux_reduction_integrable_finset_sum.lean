-- Prove2me | Theorems.hex_68.hex_3d.Thm_Auto_aux_reduction_integrable_finset_sum
-- name    : Auto.aux_reduction_integrable_finset_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:31:13.082313+00:00
-- url     : https://prove2.me/theorems/683d1368-dfb7-54e3-adf2-28434c147899
-- title:
--   Auto: aux reduction integrable finset sum
-- statement:
--   Integrability of a finite sum of one-dimensional occurrence bounds.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L2737-L2749
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L2737-L2749

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.aux_reduction_integrable_finset_sum {α : Type*} (Q : Finset α)
    (f : α → ℝ → ℝ) (hf : ∀ q ∈ Q, Integrable (f q)) :
    Integrable (fun p : ℝ => ∑ q ∈ Q, f q p) := by sorry
