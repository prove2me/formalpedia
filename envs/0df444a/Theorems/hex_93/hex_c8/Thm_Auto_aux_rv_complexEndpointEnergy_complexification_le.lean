-- Prove2me | Theorems.hex_93.hex_c8.Thm_Auto_aux_rv_complexEndpointEnergy_complexification_le
-- name    : Auto.aux_rv_complexEndpointEnergy_complexification_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:25:14.135389+00:00
-- url     : https://prove2.me/theorems/93c859e2-4bc6-5f36-83e2-692710112b90
-- title:
--   Auto: aux rv complex Endpoint Energy complexification le
-- statement:
--   The Auto construction uses the aux rv complex Endpoint Energy complexification le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L4315-L4362
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L4315-L4362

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

theorem Auto.aux_rv_complexEndpointEnergy_complexification_le {n J : ℕ}
    (t : Fin (J + 1) → ℝ) (χ : ℝ → ℝ) (f : Fin n → rteRealVector n → ℂ)
    (hint : ∀ ε : Fin n → Fin 2, ∀ j : Fin J, ∀ x : rteRealVector n, ∀ r : Fin 2,
      Integrable (fun s : ℝ ↦
        (scaleKernel (if r = 0 then t j.succ else t j.castSucc) χ s : ℂ) * ∏ i,
          (complexComponent ε f i (x + s • coordinateAxis i) : ℂ)))
    (hmem : ∀ ε : Fin n → Fin 2, ∀ j : Fin J,
      MemLp (fun x ↦ Auto.rteTwistedAverageAtScale (t j.succ) χ
          (complexComponent ε f) x -
        Auto.rteTwistedAverageAtScale (t j.castSucc) χ
          (complexComponent ε f) x) 2 volume) :
    complexEndpointEnergy J t χ f ≤
      (Fintype.card (Fin n → Fin 2) : ℝ≥0∞) *
        ∑ ε : Fin n → Fin 2, endpointEnergy J t χ (complexComponent ε f) := by sorry
