-- Prove2me | Theorems.hex_bf.hex_be.Thm_Auto_aux_generic_core_endpoint_bound
-- name    : Auto.aux_generic_core_endpoint_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:26:28.586381+00:00
-- url     : https://prove2.me/theorems/bfbe450e-1315-46a8-8155-06fec9e260ab
-- title:
--   Auto: aux generic core endpoint bound
-- statement:
--   Transfers an endpoint CMLM squared norm estimate across two exponent tuples on an
--   integrable simple-function tuple, using the common literal raw representative.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L4721-L4766
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L4721-L4766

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

theorem Auto.aux_generic_core_endpoint_bound
    {n J : ℕ} (p q : Fin n → ENNReal) [∀ i, Fact (1 ≤ p i)] [∀ i, Fact (1 ≤ q i)]
    (hp_top : ∀ i, p i ≠ ∞) (hq_top : ∀ i, q i ≠ ∞)
    (hpsum : ∑ i, (p i)⁻¹ = (2 : ENNReal)⁻¹)
    (hqsum : ∑ i, (q i)⁻¹ = (2 : ENNReal)⁻¹)
    (t : Fin (J + 1) → ℝ) (htpos : ∀ k, 0 < t k)
    (K : ℝ) (hK : 0 ≤ K)
    (g : Fin n → SimpleFunc (rteRealVector n) ℂ)
    (hg : ∀ i, Integrable (g i : rteRealVector n → ℂ) volume)
    (hsharp : ∀ r : (i : Fin n) → Lp ℂ (q i) (volume : Measure (rteRealVector n)),
      ‖RawStability.aux_endpointLpCMLM q hq_top hqsum t htpos r‖ ^ 2 ≤
        K * ∏ i, ‖r i‖ ^ 2) :
    ‖RawStability.aux_endpointLpCMLM p hp_top hpsum t htpos
        (fun i ↦ ((SimpleFunc.memLp_iff_integrable
          (ne_of_gt (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p i))) (hp_top i)).mpr
            (hg i)).toLp (g i))‖ₑ ^ 2 ≤
      ENNReal.ofReal K * ∏ i, eLpNorm (g i : rteRealVector n → ℂ) (q i) volume ^ 2 := by sorry
