-- Prove2me | Theorems.hex_a3.hex_d5.Thm_Auto_endpointEnergy_smul_tuple
-- name    : Auto.endpointEnergy_smul_tuple
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:22:11.354133+00:00
-- url     : https://prove2.me/theorems/a3d5a159-1563-54b6-9e40-b3e3a5152f4a
-- title:
--   Auto: endpoint Energy smul tuple
-- statement:
--   The Auto construction uses the endpoint Energy smul tuple property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L2039-L2079
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L2039-L2079

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_c1.hex_9f.Def_LeanNct_Auto_CalderonTransference
public import Definitions.hex_48.hex_21.Def_LeanNct_Auto_MultilinearInterpolation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.Fin.Tuple.Sort
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.endpointEnergy_smul_tuple {n : ℕ} (J : ℕ) (t : Fin (J + 1) → ℝ)
    (χ : ℝ → ℝ) (a : Fin n → ℝ) (f : Fin n → rteRealVector n → ℝ) :
    endpointEnergy J t χ (fun i x ↦ a i * f i x) =
      ‖∏ i, a i‖ₑ ^ 2 * endpointEnergy J t χ f := by sorry
