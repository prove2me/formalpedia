-- Prove2me | Theorems.hex_8e.hex_b3.Thm_GroundTheory_Automorphic_dotProduct_mulVec_single_add
-- name    : GroundTheory.Automorphic.dotProduct_mulVec_single_add
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:37:49.328916+00:00
-- url     : https://prove2.me/theorems/8eb3727e-27d6-5c19-aaa9-c16cc3a34571
-- title:
--   Automorphic: dot Product mul Vec single add
-- statement:
--   The Automorphic construction uses the dot Product mul Vec single add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/ArchBump.lean#L19-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/ArchBump.lean#L19-L26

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

theorem GroundTheory.Automorphic.dotProduct_mulVec_single_add {R : Type*} [CommRing R] [StarRing R] (A : Matrix (Fin n) (Fin n) R)
    (i j : Fin n) (x y : R) :
    (Pi.single i x + Pi.single j y) ⬝ᵥ (A *ᵥ star (Pi.single i x + Pi.single j y)) =
      x * A i i * star x + x * A i j * star y + y * A j i * star x + y * A j j * star y := by sorry
