-- Prove2me | Theorems.hex_b0.hex_55.Thm_Auto_aux_augmentedLastBaseKernel_eq_explicit
-- name    : Auto.aux_augmentedLastBaseKernel_eq_explicit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:39:52.686176+00:00
-- url     : https://prove2.me/theorems/b055ea69-6fd1-579e-a0b1-8703cb2c6498
-- title:
--   Auto: aux augmented Last Base Kernel eq explicit
-- statement:
--   The Auto construction uses the aux augmented Last Base Kernel eq explicit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L335-L365
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L335-L365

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

theorem Auto.aux_augmentedLastBaseKernel_eq_explicit
    {n : ℕ} (γ : GeometricParameters n) {hkn : γ.k ≤ n - 1}
    (i : Fin γ.k) (ι : MultiplierIndex γ) {C : ℝ}
    (w : aux_GaussianDominationWitness γ hkn i ι C)
    (b : ℕ) (m : Fin 2 → ℕ) (j : ℤ) :
    aux_augmentedLastBaseKernel γ i ι w b m j =
      fun x =>
        (∏ q ∈ Finset.univ.filter (fun q => q < i),
          gammaGaussian γ q j (x.1 q, x.2 q)) *
        aux_dominatingGaussianTerm (w.scales b m) (w.orientation b) j (x.1 i, x.2 i) *
        ∏ q ∈ Finset.univ.filter (fun q => i < q),
          gammaGaussian γ q (j - 1) (x.1 q, x.2 q) := by sorry
