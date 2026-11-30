-- Prove2me | Theorems.hex_73.hex_5d.Thm_ExoticMean_Counterexample_no_representation
-- name    : ExoticMean.Counterexample.no_representation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:20:41.625425+00:00
-- url     : https://prove2.me/theorems/735d7dc5-0df0-5f5a-b640-37ff910c42d3
-- title:
--   Counterexample: no representation
-- statement:
--   **Proposition 3.3** (`prop:no-representation`). There is an abstract linear control
--   system with `p = ∞`, `X = U = ℝ` and `T_t = Id` such that (i) `κ(t) = t` for `t ≥ 0`,
--   (ii) it has no integral representation, (iii) it is not `E_F`-admissible for any Young
--   function `F`.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/NoRepresentation.lean#L482-L490
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/NoRepresentation.lean#L482-L490

module
public import Definitions.hex_65.hex_6f.Def_ALCS_Definitions
public import Definitions.hex_1f.hex_c7.Def_ALCS_Examples_Periodization
public import Definitions.hex_41.hex_15.Def_ALCS_Examples_NoRepresentation
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology BigOperators
open ExoticMean ExoticMean.Counterexample
attribute [local instance] ExoticMean.Counterexample._p2m_local_instance_df173129e1_47
open Periodization

theorem ExoticMean.Counterexample.no_representation :
    ∃ S : ALCS ℝ ℝ ℝ ∞,
      (∀ t : ℝ, 0 ≤ t → S.T t = ContinuousLinearMap.id ℝ ℝ) ∧
      (∀ t : ℝ, 0 ≤ t → ‖S.Φ t‖ = t) ∧
      ¬ HasIntegralRepresentation S ∧
      ∀ F : YoungFunction, ¬ EFAdmissible S F := by sorry
