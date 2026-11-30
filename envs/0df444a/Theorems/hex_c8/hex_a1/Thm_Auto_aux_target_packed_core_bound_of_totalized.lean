-- Prove2me | Theorems.hex_c8.hex_a1.Thm_Auto_aux_target_packed_core_bound_of_totalized
-- name    : Auto.aux_target_packed_core_bound_of_totalized
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:26:29.60218+00:00
-- url     : https://prove2.me/theorems/c8a18e04-6f47-5ade-8b4c-ddbb43295dee
-- title:
--   Auto: aux target packed core bound of totalized
-- statement:
--   Rephrases the interpolation estimate on literal integrable simple functions as the
--   common-core estimate used by the final dense-range propagation.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L5000-L5057
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L5000-L5057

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

theorem Auto.aux_target_packed_core_bound_of_totalized
    {n J : ℕ} (p : Fin n → ENNReal) [∀ i, Fact (1 ≤ p i)]
    (hp_top : ∀ i, p i ≠ ∞)
    (hsum : ∑ i, (p i)⁻¹ = (2 : ENNReal)⁻¹)
    (t : Fin (J + 1) → ℝ) (htpos : ∀ k, 0 < t k)
    (D : ℝ)
    (hsimple : ∀ g : Fin n → SimpleFunc (rteRealVector n) ℂ,
      (∀ i, Integrable (g i : rteRealVector n → ℂ) volume) →
        ‖Auto.aux_extendLpCMLMToSimpleFuncIntegrable
          p volume hp_top (RawStability.aux_endpointLpCMLM p hp_top hsum t htpos) g‖ₑ ^ 2 ≤
          ENNReal.ofReal D * ∏ i, eLpNorm (g i : rteRealVector n → ℂ) (p i) volume ^ 2) :
    ∀ x : ∀ _i,
      Auto.aux_integrableSimpleFuncSubmodule
        (volume : Measure (rteRealVector n)),
      ‖RawStability.aux_endpointLpCMLM p hp_top hsum t htpos
          (fun i ↦ Auto.aux_integrableSimpleFuncToLp
            (p i) volume (hp_top i) (x i))‖ₑ ^ 2 ≤
        ENNReal.ofReal D * ∏ i,
          ‖Auto.aux_integrableSimpleFuncToLp
            (p i) volume (hp_top i) (x i)‖ₑ ^ 2 := by sorry
