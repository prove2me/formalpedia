-- Prove2me | Theorems.hex_d4.hex_2f.Thm_Auto_aux_normASum_twistedAverage_add_of_memLp
-- name    : Auto.aux_normASum_twistedAverage_add_of_memLp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:46:37.502001+00:00
-- url     : https://prove2.me/theorems/d42fcc74-92d6-5c6f-9b92-97603cba96a6
-- title:
--   Auto: aux norm ASum twisted Average add of mem Lp
-- statement:
--   The Auto construction uses the aux norm ASum twisted Average add of mem Lp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L420-L472
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L420-L472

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

theorem Auto.aux_normASum_twistedAverage_add_of_memLp {n : ℕ}
    (f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ)
    (K : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) → ℝ)
    (hK0 : MemW0 K)
    (u v : ℝ → ℝ) (hu : MemLp u 2 volume) (hv : MemLp v 2 volume)
    (hK : ∀ x s, K (x, s) = ∏ i,
      f i (x + (s 0) • WithLp.toLp 2 (Pi.single i (1 : ℝ)))) :
    twistedAverage (u + v) (fun i x ↦ f i x) =
      twistedAverage u (fun i x ↦ f i x) + twistedAverage v (fun i x ↦ f i x) := by sorry
