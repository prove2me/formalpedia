-- Prove2me | Theorems.hex_ac.hex_4f.Thm_Auto_aux_inductPositiveTerms_gaussianBase_terminal_mem
-- name    : Auto.aux_inductPositiveTerms.gaussianBase_terminal_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:41:24.045128+00:00
-- url     : https://prove2.me/theorems/ac4fc4b1-2c0f-5b2c-8e63-a51044089235
-- title:
--   aux induct Positive Terms: gaussian Base terminal mem
-- statement:
--   The aux induct Positive Terms construction uses the gaussian Base terminal mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L1533-L1551
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L1533-L1551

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

theorem Auto.aux_inductPositiveTerms.gaussianBase_terminal_mem {n : ℕ}
    (γ : GeometricParameters n) {hkn : γ.k ≤ n - 1}
    (i : Fin γ.k) (ι : MultiplierIndex γ) {C : ℝ}
    (w : aux_GaussianDominationWitness γ hkn i ι C)
    (b : ℕ) (hb : b ∈ w.B) (m : Fin 2 → ℕ) :
    MemKernelSequence (γ.k + 1)
      (fun j => tensorSquareExtension (γ.k + 1) (by omega) (Fin.last γ.k)
        (gaussianBase γ i ι w b m j) (sigmaMultiplier γ ι i j)) := by sorry
