-- Prove2me | Theorems.hex_c6.hex_1b.Thm_GroundTheory_Automorphic_frobSq_eq_trace
-- name    : GroundTheory.Automorphic.frobSq_eq_trace
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:30:06.636326+00:00
-- url     : https://prove2.me/theorems/c61b2d52-bc80-5d4f-89f1-66d1069be75f
-- title:
--   Automorphic: frob Sq eq trace
-- statement:
--   The Automorphic construction uses the frob Sq eq trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/ArchBump.lean#L125-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/ArchBump.lean#L125-L130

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
variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

theorem GroundTheory.Automorphic.frobSq_eq_trace (M : Matrix (Fin n) (Fin n) 𝕜) : (frobSq M : 𝕜) = Matrix.trace (Mᴴ * M) := by sorry
