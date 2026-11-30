-- Prove2me | Theorems.hex_54.hex_b4.Thm_Auto_aux_inductPositiveTerms_sumGaussianBase_eq
-- name    : Auto.aux_inductPositiveTerms.sumGaussianBase_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:41:20.640152+00:00
-- url     : https://prove2.me/theorems/54b4852a-6453-4144-84e6-c21d337748b7
-- title:
--   aux induct Positive Terms: sum Gaussian Base eq
-- statement:
--   The aux induct Positive Terms construction uses the sum Gaussian Base eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L1360-L1372
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L1360-L1372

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

theorem Auto.aux_inductPositiveTerms.sumGaussianBase_eq {n : ℕ}
    (γ : GeometricParameters n) {hkn : γ.k ≤ n - 1}
    (i : Fin γ.k) (ι : MultiplierIndex γ) {C : ℝ}
    (w : aux_GaussianDominationWitness γ hkn i ι C)
    (m : Fin 2 → ℕ) (j : ℤ) (x : RealVector γ.k × RealVector γ.k) :
    (∑ b ∈ w.B, gaussianBase γ i ι w b m j x) =
      outerGaussianProduct γ i j x *
        ∑ b ∈ w.B,
          aux_dominatingGaussianTerm (w.scales b m) (w.orientation b) j (x.1 i, x.2 i) := by sorry
