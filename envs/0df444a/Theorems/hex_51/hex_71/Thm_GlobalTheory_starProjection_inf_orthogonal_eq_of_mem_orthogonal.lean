-- Prove2me | Theorems.hex_51.hex_71.Thm_GlobalTheory_starProjection_inf_orthogonal_eq_of_mem_orthogonal
-- name    : GlobalTheory.starProjection_inf_orthogonal_eq_of_mem_orthogonal
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:41:48.311083+00:00
-- url     : https://prove2.me/theorems/5171b078-162e-5875-85bc-87ad8f888a38
-- title:
--   Global Theory: star Projection inf orthogonal eq of mem orthogonal
-- statement:
--   The Global Theory construction uses the star Projection inf orthogonal eq of mem orthogonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StarProjectionInfOrthogonalEqOfMemOrthogonal.lean#L19-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StarProjectionInfOrthogonalEqOfMemOrthogonal.lean#L19-L29

import Mathlib
import Definitions.hex_46.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StarProjectionInfOrthogonalEqOfMemOrthogonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open scoped InnerProductSpace
open GlobalTheory

theorem GlobalTheory.starProjection_inf_orthogonal_eq_of_mem_orthogonal {n : ℕ}
    (C C' : Submodule ℂ (EuclideanSpace ℂ (Fin n))) (h : C' ≤ C) (v : EuclideanSpace ℂ (Fin n))
    (hv : v ∈ C'ᗮ) : (C ⊓ C'ᗮ).starProjection v = C.starProjection v := by sorry
