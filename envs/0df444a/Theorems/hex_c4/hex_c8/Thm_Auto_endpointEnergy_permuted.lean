-- Prove2me | Theorems.hex_c4.hex_c8.Thm_Auto_endpointEnergy_permuted
-- name    : Auto.endpointEnergy_permuted
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:22:35.71813+00:00
-- url     : https://prove2.me/theorems/c4c86fed-5b6c-5a8d-9622-26c611e54ffc
-- title:
--   Auto: endpoint Energy permuted
-- statement:
--   The Auto construction uses the endpoint Energy permuted property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L2251-L2283
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L2251-L2283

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

theorem Auto.endpointEnergy_permuted {n : ℕ} (hn : 2 ≤ n)
    (π : Equiv.Perm (Fin n)) (J : ℕ) (t : Fin (J + 1) → ℝ)
    (htpos : ∀ j, 0 < t j)
    (f : Fin n → SchwartzMap (rteRealVector n) ℝ) :
    endpointEnergy J t unitIntervalKernel (fun i x ↦ permutedSchwartz π f i x) =
      endpointEnergy J t unitIntervalKernel (fun i x ↦ f i x) := by sorry
