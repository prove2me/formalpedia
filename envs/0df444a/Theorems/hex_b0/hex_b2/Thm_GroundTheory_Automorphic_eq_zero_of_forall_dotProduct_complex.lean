-- Prove2me | Theorems.hex_b0.hex_b2.Thm_GroundTheory_Automorphic_eq_zero_of_forall_dotProduct_complex
-- name    : GroundTheory.Automorphic.eq_zero_of_forall_dotProduct_complex
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:59:37.337373+00:00
-- url     : https://prove2.me/theorems/b0b21bef-4c3d-5263-844d-2c74cfe1bd3d
-- title:
--   Automorphic: eq zero of forall dot Product complex
-- statement:
--   The Automorphic construction uses the eq zero of forall dot Product complex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/ArchBump.lean#L44-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/ArchBump.lean#L44-L71

import Mathlib
import Definitions.hex_f2.hex_27.Def_GroundTheory_AutomorphicForms_L2LocalComponents_ArchPolar
import Definitions.hex_90.hex_b3.Def_GroundTheory_AutomorphicForms_L2LocalComponents_ArchHaar
import Definitions.hex_0b.hex_03.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_CartanBasis
import Definitions.hex_28.hex_15.Def_GroundTheory_AutomorphicForms_L2LocalComponents_ArchBump
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Matrix MeasureTheory Topology Filter
open scoped NumberField.AdeleRing ContDiff Manifold
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
variable {n : ℕ}

theorem GroundTheory.Automorphic.eq_zero_of_forall_dotProduct_complex {A : Matrix (Fin n) (Fin n) ℂ} (hA : Aᴴ = A)
    (h : ∀ z : Fin n → ℂ, z ⬝ᵥ (A *ᵥ star z) = 0) : A = 0 := by sorry
