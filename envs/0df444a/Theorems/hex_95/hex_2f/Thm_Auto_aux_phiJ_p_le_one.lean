-- Prove2me | Theorems.hex_95.hex_2f.Thm_Auto_aux_phiJ_p_le_one
-- name    : Auto.aux_phiJ_p_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:51:18.657138+00:00
-- url     : https://prove2.me/theorems/952fc9ac-bcdf-519e-b46a-bf4550a31fb9
-- title:
--   Auto: aux phi J p le one
-- statement:
--   The Auto construction uses the aux phi J p le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L2264-L2270
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L2264-L2270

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

theorem Auto.aux_phiJ_p_le_one (Psi : SchwartzMap (EuclideanSpace ℝ (Fin 2)) ℝ)
    (hderiv : ∀ m : ℕ, m < 3 → ∀ xi : ℝ,
      ‖iteratedDeriv m (aux_phiJ_P Psi) xi‖ ≤ 1)
    (xi : ℝ) : aux_phiJ_p Psi xi ≤ 1 := by sorry
