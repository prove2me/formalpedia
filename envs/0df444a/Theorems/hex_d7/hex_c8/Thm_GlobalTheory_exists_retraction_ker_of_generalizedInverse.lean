-- Prove2me | Theorems.hex_d7.hex_c8.Thm_GlobalTheory_exists_retraction_ker_of_generalizedInverse
-- name    : GlobalTheory.exists_retraction_ker_of_generalizedInverse
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:02:24.935341+00:00
-- url     : https://prove2.me/theorems/d7c88675-2a4d-56b8-bcf7-85943f7c330b
-- title:
--   Global Theory: exists retraction ker of generalized Inverse
-- statement:
--   The Global Theory construction uses the exists retraction ker of generalized Inverse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ProjectiveCokerOfIsLocallyConstantFinrankRange.lean#L147-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ProjectiveCokerOfIsLocallyConstantFinrankRange.lean#L147-L153

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_dc.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ProjectiveOfIsLocallyConstantFinrankFiber
import Definitions.hex_a7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProjectiveCokerOfIsLocallyConstantFinrankRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct Module Function Filter Topology
open GlobalTheory
open Semicont
variable {R : Type*} [CommRing R] {E F : Type*} [AddCommGroup E] [Module R E]
  [AddCommGroup F] [Module R F]

theorem GlobalTheory.exists_retraction_ker_of_generalizedInverse (φ : E →ₗ[R] F) (s : F →ₗ[R] E)
    (hs : φ ∘ₗ s ∘ₗ φ = φ) :
    ∃ r : E →ₗ[R] LinearMap.ker φ, r ∘ₗ (LinearMap.ker φ).subtype = LinearMap.id := by sorry
