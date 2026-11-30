-- Prove2me | Theorems.hex_90.hex_06.Thm_Auto_aux_phiJ_p_deriv_bound
-- name    : Auto.aux_phiJ_p_deriv_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:56:10.600383+00:00
-- url     : https://prove2.me/theorems/9006188f-adbb-59f7-9db2-96bc6edc4fc3
-- title:
--   Auto: aux phi J p deriv bound
-- statement:
--   The Auto construction uses the aux phi J p deriv bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L2314-L2334
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L2314-L2334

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

theorem Auto.aux_phiJ_p_deriv_bound (Psi : SchwartzMap (EuclideanSpace ℝ (Fin 2)) ℝ)
    (hsym : ∀ u : EuclideanSpace ℝ (Fin 2),
      Psi u = Psi (Auto.aux_swapTwo u))
    (hderiv : ∀ m : ℕ, m < 3 → ∀ xi : ℝ,
      ‖iteratedDeriv m (aux_phiJ_P Psi) xi‖ ≤ 1)
    (m : ℕ) (hm : m < 3) (xi : ℝ) :
    |iteratedDeriv m (aux_phiJ_p Psi) xi| ≤ 1 := by sorry
