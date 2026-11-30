-- Prove2me | Theorems.hex_5c.hex_4c.Thm_Auto_aux_mainAuxOne_scaledWindowSchwartz_deriv
-- name    : Auto.aux_mainAuxOne_scaledWindowSchwartz_deriv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:02:03.228162+00:00
-- url     : https://prove2.me/theorems/5c4c636f-bc24-585f-a153-83602c322ddc
-- title:
--   Auto: aux main Aux One scaled Window Schwartz deriv
-- statement:
--   The Auto construction uses the aux main Aux One scaled Window Schwartz deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L250-L312
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L250-L312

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

theorem Auto.aux_mainAuxOne_scaledWindowSchwartz_deriv (psi : SchwartzMap ℝ ℝ)
    (hpsi : aux_mainAuxiliaryHypotheses psi) (t : ℝ) (ht : t ∈ Set.Icc 1 2) :
    ∀ m : ℕ, m < 3 → ∀ xi : ℝ,
      ‖iteratedDeriv m
        (FourierTransform.fourier
          (fun x : ℝ => (aux_mainAuxOne_scaledWindowSchwartz psi t
            (lt_of_lt_of_le zero_lt_one ht.1) x : ℂ))) xi‖ ≤ 1 := by sorry
