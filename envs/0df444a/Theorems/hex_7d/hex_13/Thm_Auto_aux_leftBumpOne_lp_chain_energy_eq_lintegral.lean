-- Prove2me | Theorems.hex_7d.hex_13.Thm_Auto_aux_leftBumpOne_lp_chain_energy_eq_lintegral
-- name    : Auto.aux_leftBumpOne_lp_chain_energy_eq_lintegral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:12:26.883586+00:00
-- url     : https://prove2.me/theorems/7d136a32-bb69-59c9-89f1-cfe6d7378491
-- title:
--   Auto: aux left Bump One lp chain energy eq lintegral
-- statement:
--   The Auto construction uses the aux left Bump One lp chain energy eq lintegral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L9853-L9895
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L9853-L9895

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.aux_leftBumpOne_lp_chain_energy_eq_lintegral {n : ℕ} (hn : 2 ≤ n)
    (phi : SchwartzMap ℝ ℝ) (f : ReductionNormalizedTuple n) (J : ℕ) (k : ℤ)
    (u : Fin (J + 1) → aux_dyadicInterval k) (_hu : Monotone u) :
    (∑ j : Fin J,
      ‖aux_leftBumpOne_averageLp hn phi f (u j.succ) -
        aux_leftBumpOne_averageLp hn phi f (u j.castSucc)‖ₑ ^ (2 : ℝ)) =
      ∫⁻ x,
        ∑ j : Fin J,
          ‖twistedAverageAtScale (u j.succ) (fun q ↦ phi q) (fun i y ↦ f.1 i y) x -
            twistedAverageAtScale (u j.castSucc) (fun q ↦ phi q)
              (fun i y ↦ f.1 i y) x‖ₑ ^ (2 : ℝ) := by sorry
