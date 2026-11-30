-- Prove2me | Theorems.hex_4c.hex_57.Thm_Auto_aux_reductionDecay_sum_rpow
-- name    : Auto.aux_reductionDecay_sum_rpow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:53:03.169285+00:00
-- url     : https://prove2.me/theorems/4c57df63-cdff-4939-804c-caf46f87d2ba
-- title:
--   Auto: aux reduction Decay sum rpow
-- statement:
--   The dyadic Gaussian expansion has the required one-quarter decay for
--   every exponent at most two.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L6783-L6853
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L6783-L6853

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

theorem Auto.aux_reductionDecay_sum_rpow (h : ℕ) {q : ℝ} (hq : q ≤ 2) :
    Real.rpow 2 (-((h : ℝ) / 3)) *
      (∑' m : Fin 2 → ℕ, gaussianExpansionWeight m *
        Real.rpow ((h : ℝ) + 1 + (m 0 : ℝ) + (m 1 : ℝ)) q) ≤
      (2 : ℝ) ^ (18 : ℕ) * Real.rpow 2 (-((h : ℝ) / 4)) := by sorry
