-- Prove2me | Theorems.hex_76.hex_0b.Thm_PositivityTheory_KB_StokesSlices_alternatingMap_sub_base_eq_alternating_sum_removeNth
-- name    : PositivityTheory.KB.StokesSlices.alternatingMap_sub_base_eq_alternating_sum_removeNth
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T16:00:04.344137+00:00
-- url     : https://prove2.me/theorems/760b6acf-33cd-5253-803c-d32838fa3081
-- title:
--   Stokes Slices: alternating Map sub base eq alternating sum remove Nth
-- statement:
--   The Stokes Slices construction uses the alternating Map sub base eq alternating sum remove Nth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/StokesSimplices/AlternatingMapSubBaseEqAlternatingSumRemoveNth.lean#L50-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/StokesSimplices/AlternatingMapSubBaseEqAlternatingSumRemoveNth.lean#L50-L73

import Definitions.hex_c7.hex_e4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_StokesSimplices_SubSlice
import Definitions.hex_67.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_StokesSimplices_AlternatingMapSubBaseEqAlternatingSumRemoveNth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Function
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.StokesSlices
variable {V : Type} [AddCommGroup V] [Module ℝ V]

theorem PositivityTheory.KB.StokesSlices.alternatingMap_sub_base_eq_alternating_sum_removeNth (q : ℕ) (f : V [⋀^Fin q]→ₗ[ℝ] ℝ) (v : Fin (q + 1) → V) :
    f (fun j => v j.succ - v 0) = ∑ i : Fin (q + 1), (-1 : ℝ) ^ (i : ℕ) * f (i.removeNth v) := by sorry
