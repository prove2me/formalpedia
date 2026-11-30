-- Prove2me | Theorems.hex_c3.hex_50.Thm_Auto_aux_endpoint_core_bound_from_schwartz
-- name    : Auto.aux_endpoint_core_bound_from_schwartz
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:26:03.4685+00:00
-- url     : https://prove2.me/theorems/c35020aa-6fee-5662-8fd0-e22b4ded395e
-- title:
--   Auto: aux endpoint core bound from schwartz
-- statement:
--   The sharp real Schwartz endpoint estimate supplies the simple-function endpoint
--   premise needed for the common-integrable interpolation totalization.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L4772-L4840
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L4772-L4840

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

theorem Auto.aux_endpoint_core_bound_from_schwartz
    {n J : ℕ} (hn : 2 ≤ n) (hJ : 0 < J)
    (p : Fin n → ENNReal) [∀ i, Fact (1 ≤ p i)]
    (hp_top : ∀ i, p i ≠ ∞)
    (hpsum : ∑ i, (p i)⁻¹ = (2 : ENNReal)⁻¹)
    (t : Fin (J + 1) → ℝ) (htpos : ∀ k, 0 < t k)
    (π : Equiv.Perm (Fin n))
    (hqsum : ∑ i, (mainEndpointExponent n (π i))⁻¹ = (2 : ENNReal)⁻¹)
    (hreal : ∀ f : Fin n → SchwartzMap (rteRealVector n) ℝ,
      endpointEnergy J t unitIntervalKernel (fun i x ↦ f i x) ≤
        ENNReal.ofReal ((2 : ℝ) ^ 666) * ENNReal.ofReal (jumpGrowth n J) *
          ∏ i, eLpNorm (f i) (mainEndpointExponent n (π i)) volume ^ 2)
    (g : Fin n → SimpleFunc (rteRealVector n) ℂ)
    (hg : ∀ i, Integrable (g i : rteRealVector n → ℂ) volume) :
    ‖RawStability.aux_endpointLpCMLM p hp_top hpsum t htpos
        (fun i ↦ ((SimpleFunc.memLp_iff_integrable
          (ne_of_gt (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p i))) (hp_top i)).mpr
            (hg i)).toLp (g i))‖ₑ ^ 2 ≤
      ENNReal.ofReal (C_interpolated_real_variable_estimate n * jumpGrowth n J) *
        ∏ i, eLpNorm (g i : rteRealVector n → ℂ)
          (mainEndpointExponent n (π i)) volume ^ 2 := by sorry
