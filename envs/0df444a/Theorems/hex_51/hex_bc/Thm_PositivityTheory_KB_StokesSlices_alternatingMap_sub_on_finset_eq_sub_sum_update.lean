-- Prove2me | Theorems.hex_51.hex_bc.Thm_PositivityTheory_KB_StokesSlices_alternatingMap_sub_on_finset_eq_sub_sum_update
-- name    : PositivityTheory.KB.StokesSlices.alternatingMap_sub_on_finset_eq_sub_sum_update
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T16:00:03.605881+00:00
-- url     : https://prove2.me/theorems/51bcb028-55bf-5b95-89b3-bd5edec13c72
-- title:
--   Stokes Slices: alternating Map sub on finset eq sub sum update
-- statement:
--   The Stokes Slices construction uses the alternating Map sub on finset eq sub sum update property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/StokesSimplices/AlternatingMapSubBaseEqAlternatingSumRemoveNth.lean#L11-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/StokesSimplices/AlternatingMapSubBaseEqAlternatingSumRemoveNth.lean#L11-L41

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

theorem PositivityTheory.KB.StokesSlices.alternatingMap_sub_on_finset_eq_sub_sum_update {q : ℕ} (f : V [⋀^Fin q]→ₗ[ℝ] ℝ) (x : V) (S : Finset (Fin q)) :
    ∀ u : Fin q → V, f (fun j => if j ∈ S then u j - x else u j) =
      f u - ∑ j ∈ S, f (update u j x) := by sorry
