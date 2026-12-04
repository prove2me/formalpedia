-- Prove2me | Theorems.hex_7b.hex_d6.Thm_GroundTheory_Automorphic_frobSq_conj
-- name    : GroundTheory.Automorphic.frobSq_conj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:38:41.62793+00:00
-- url     : https://prove2.me/theorems/7bd6bdbf-d747-5e99-a3b3-01573c4b866a
-- title:
--   Automorphic: frob Sq conj
-- statement:
--   The Automorphic construction uses the frob Sq conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/ArchBump.lean#L132-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/ArchBump.lean#L132-L145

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

theorem GroundTheory.Automorphic.frobSq_conj {U : Matrix (Fin n) (Fin n) 𝕜} (hU : U ∈ unitaryGroup (Fin n) 𝕜)
    (M : Matrix (Fin n) (Fin n) 𝕜) : frobSq (U * M * star U) = frobSq M := by sorry
