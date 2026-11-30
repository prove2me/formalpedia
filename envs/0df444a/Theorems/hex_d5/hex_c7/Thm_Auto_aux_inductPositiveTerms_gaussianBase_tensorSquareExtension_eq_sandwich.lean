-- Prove2me | Theorems.hex_d5.hex_c7.Thm_Auto_aux_inductPositiveTerms_gaussianBase_tensorSquareExtension_eq_sandwich
-- name    : Auto.aux_inductPositiveTerms.gaussianBase_tensorSquareExtension_eq_sandwich
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:29:56.747723+00:00
-- url     : https://prove2.me/theorems/d5c72c20-9c7e-4abd-80d1-718392c726c4
-- title:
--   aux induct Positive Terms: gaussian Base tensor Square Extension eq sandwich
-- statement:
--   The aux induct Positive Terms construction uses the gaussian Base tensor Square Extension eq sandwich property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L1471-L1496
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L1471-L1496

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section
open Auto.aux_inductPositiveTerms

theorem Auto.aux_inductPositiveTerms.gaussianBase_tensorSquareExtension_eq_sandwich {n : ℕ}
    (γ : GeometricParameters n) {hkn : γ.k ≤ n - 1}
    (i : Fin γ.k) (ι : MultiplierIndex γ) {C : ℝ}
    (w : aux_GaussianDominationWitness γ hkn i ι C)
    (b : ℕ) (hb : b ∈ w.B) (m : Fin 2 → ℕ) (j : ℤ) :
    tensorSquareExtension (γ.k + 1) (by omega) (Fin.last γ.k)
      (gaussianBase γ i ι w b m j) (sigmaMultiplier γ ι i j) =
    sandwichKernel (aux_augmentedIncreaseParameters γ i ι w b hb m)
      (aux_sMultiplierTensorSquare (aux_augmentedIncreaseParameters γ i ι w b hb m))
      (Fin.last γ.k) j := by sorry
