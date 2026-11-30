-- Prove2me | Theorems.hex_ce.hex_b7.Thm_Auto_aux_phiJ_q_iteratedDeriv_eq_outer
-- name    : Auto.aux_phiJ_q_iteratedDeriv_eq_outer
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:43:31.050442+00:00
-- url     : https://prove2.me/theorems/ceb7a0e3-a8c5-5d6f-91a1-2c7cdfe39cd3
-- title:
--   Auto: aux phi J q iterated Deriv eq outer
-- statement:
--   The Auto construction uses the aux phi J q iterated Deriv eq outer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L2065-L2073
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L2065-L2073

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.aux_phiJ_q_iteratedDeriv_eq_outer
    (A : Set ℝ) (theta p : ℝ → ℝ) (hAclosed : IsClosed A)
    (htheta_nonneg : ∀ x, 0 ≤ theta x)
    (hp_off : ∀ x ∉ A, p x = 0)
    {x : ℝ} (hx : x ∉ A) (m : ℕ) :
    iteratedDeriv m (aux_phiJ_q theta p) x = iteratedDeriv m (fun y => √2 * theta y) x := by sorry
