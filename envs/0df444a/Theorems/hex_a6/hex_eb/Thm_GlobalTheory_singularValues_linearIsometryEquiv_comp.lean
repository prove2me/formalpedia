-- Prove2me | Theorems.hex_a6.hex_eb.Thm_GlobalTheory_singularValues_linearIsometryEquiv_comp
-- name    : GlobalTheory.singularValues_linearIsometryEquiv_comp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:35:34.397205+00:00
-- url     : https://prove2.me/theorems/a6eb2c25-7483-5a1d-870c-bedd98cdc31d
-- title:
--   Global Theory: singular Values linear Isometry Equiv comp
-- statement:
--   The Global Theory construction uses the singular Values linear Isometry Equiv comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SingularValuesSubmatrix.lean#L7-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SingularValuesSubmatrix.lean#L7-L38

import Mathlib
import Definitions.hex_11.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SingularValuesSubmatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Module

theorem GlobalTheory.singularValues_linearIsometryEquiv_comp {E E' F F' : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup F'] [InnerProductSpace ℂ F'] [FiniteDimensional ℂ F']
    (T : E →ₗ[ℂ] F) (e : E' ≃ₗᵢ[ℂ] E) (f : F ≃ₗᵢ[ℂ] F') :
    (f.toLinearEquiv.toLinearMap ∘ₗ T ∘ₗ e.toLinearEquiv.toLinearMap).singularValues =
      T.singularValues := by sorry
