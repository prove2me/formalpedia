-- Prove2me | Theorems.hex_9e.hex_77.Thm_Auto_aux_bootstrap_energy_core
-- name    : Auto.aux_bootstrap_energy_core
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:01:23.8134+00:00
-- url     : https://prove2.me/theorems/9e77ea8c-ce95-59cf-8c75-ce826a301b64
-- title:
--   Auto: aux bootstrap energy core
-- statement:
--   The Auto construction uses the aux bootstrap energy core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L2651-L2697
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L2651-L2697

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

theorem Auto.aux_bootstrap_energy_core {J : ℕ} (a : ℤ → ℝ≥0∞)
    (d : ℤ → ℤ → ℝ≥0∞)
    (hd : ∀ u v, d u v ≤ a u + a v) :
    (⨆ ks : {u : Fin (J + 1) → ℤ // StrictMono u},
      ∑ j : Fin J, d (ks.1 j.succ) (ks.1 j.castSucc) ^ 2) ≤
      4 * ⨆ ks : {u : Fin J → ℤ // StrictMono u},
        ∑ j, a (ks.1 j) ^ 2 := by sorry
