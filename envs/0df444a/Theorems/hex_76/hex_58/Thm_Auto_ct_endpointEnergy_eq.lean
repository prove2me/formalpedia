-- Prove2me | Theorems.hex_76.hex_58.Thm_Auto_ct_endpointEnergy_eq
-- name    : Auto.ct_endpointEnergy_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:27:19.291147+00:00
-- url     : https://prove2.me/theorems/765862c6-9885-5574-9685-e53a12004eee
-- title:
--   Auto: ct endpoint Energy eq
-- statement:
--   The Auto construction uses the ct endpoint Energy eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L5467-L5477
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L5467-L5477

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

theorem Auto.ct_endpointEnergy_eq {n J : ℕ} (t : Fin (J + 1) → ℝ)
    (ht : ∀ j, 0 < t j)
    (f : Fin n → Auto.ctRealVector n → ℝ) :
    Auto.ctEndpointEnergy J t
      Auto.ctUnitIntervalKernel f =
      endpointEnergy J t unitIntervalKernel f := by sorry
