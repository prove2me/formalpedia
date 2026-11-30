-- Prove2me | Theorems.hex_d5.hex_98.Thm_Auto_aux_rv_complexEndpointEnergy_complexification_schwartz
-- name    : Auto.aux_rv_complexEndpointEnergy_complexification_schwartz
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:25:39.583719+00:00
-- url     : https://prove2.me/theorems/d5987c94-35f3-567a-b977-84cd189be5e7
-- title:
--   Auto: aux rv complex Endpoint Energy complexification schwartz
-- statement:
--   The Auto construction uses the aux rv complex Endpoint Energy complexification schwartz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L4464-L4516
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L4464-L4516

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

theorem Auto.aux_rv_complexEndpointEnergy_complexification_schwartz {n J : ℕ}
    (hn : 2 ≤ n) (p : Fin n → ℝ≥0∞) (t : Fin (J + 1) → ℝ)
    (htpos : ∀ j, 0 < t j)
    (f : Fin n → SchwartzMap (rteRealVector n) ℂ) (B : ℝ≥0∞)
    (hreal : ∀ g : Fin n → SchwartzMap (rteRealVector n) ℝ,
      endpointEnergy J t unitIntervalKernel (fun i x ↦ g i x) ≤
        B * ∏ i, eLpNorm (g i) (p i) volume ^ 2) :
    complexEndpointEnergy J t unitIntervalKernel (fun i x ↦ f i x) ≤
      (2 : ℝ≥0∞) ^ (2 * n) *
        (B * ∏ i, eLpNorm (f i) (p i) volume ^ 2) := by sorry
