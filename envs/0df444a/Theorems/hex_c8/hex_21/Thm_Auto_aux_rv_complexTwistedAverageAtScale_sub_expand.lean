-- Prove2me | Theorems.hex_c8.hex_21.Thm_Auto_aux_rv_complexTwistedAverageAtScale_sub_expand
-- name    : Auto.aux_rv_complexTwistedAverageAtScale_sub_expand
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:25:20.853758+00:00
-- url     : https://prove2.me/theorems/c8216332-44b5-408a-b416-19569b37ce7c
-- title:
--   Auto: aux rv complex Twisted Average At Scale sub expand
-- statement:
--   The Auto construction uses the aux rv complex Twisted Average At Scale sub expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L4215-L4237
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L4215-L4237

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

theorem Auto.aux_rv_complexTwistedAverageAtScale_sub_expand {n : ℕ}
    (a b : ℝ) (χ : ℝ → ℝ) (f : Fin n → rteRealVector n → ℂ) (x : rteRealVector n)
    (hinta : ∀ ε : Fin n → Fin 2, Integrable (fun s : ℝ ↦
      (scaleKernel a χ s : ℂ) * ∏ i,
        (complexComponent ε f i (x + s • coordinateAxis i) : ℂ)))
    (hintb : ∀ ε : Fin n → Fin 2, Integrable (fun s : ℝ ↦
      (scaleKernel b χ s : ℂ) * ∏ i,
        (complexComponent ε f i (x + s • coordinateAxis i) : ℂ))) :
    complexTwistedAverageAtScale a χ f x - complexTwistedAverageAtScale b χ f x =
      ∑ ε : Fin n → Fin 2, aux_rv_complexComponentPhase ε *
        ((Auto.rteTwistedAverageAtScale a χ (complexComponent ε f) x -
          Auto.rteTwistedAverageAtScale b χ (complexComponent ε f) x : ℝ) : ℂ) := by sorry
