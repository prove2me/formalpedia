-- Prove2me | Theorems.hex_89.hex_1a.Thm_GroundTheory_Automorphic_Spherical_altQuot_sum
-- name    : GroundTheory.Automorphic.Spherical.altQuot_sum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T15:31:57.791755+00:00
-- url     : https://prove2.me/theorems/891ae3cf-7dc8-5b12-8af1-79c5817f53a0
-- title:
--   Spherical: alt Quot sum
-- statement:
--   The Spherical construction uses the alt Quot sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldAlternant.lean#L304-L306
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldAlternant.lean#L304-L306

import Mathlib
import Definitions.hex_56.hex_72.Def_GroundTheory_AutomorphicForms_MacdonaldRecursion
import Definitions.hex_e1.hex_8d.Def_GroundTheory_AutomorphicForms_MacdonaldAlternant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Spherical
open AddMonoidAlgebra Finset
variable {n : ℕ}

theorem GroundTheory.Automorphic.Spherical.altQuot_sum {ι : Type*} (s : Finset ι) (f : ι → LaurentRing n) :
    altQuot (∑ i ∈ s, f i) = ∑ i ∈ s, altQuot (f i) := by sorry
