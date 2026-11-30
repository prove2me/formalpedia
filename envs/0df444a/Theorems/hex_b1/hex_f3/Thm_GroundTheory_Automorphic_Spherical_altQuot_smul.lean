-- Prove2me | Theorems.hex_b1.hex_f3.Thm_GroundTheory_Automorphic_Spherical_altQuot_smul
-- name    : GroundTheory.Automorphic.Spherical.altQuot_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T15:31:50.658242+00:00
-- url     : https://prove2.me/theorems/b1f38a34-a601-5e7f-af60-3fe203c8da55
-- title:
--   Spherical: alt Quot smul
-- statement:
--   The Spherical construction uses the alt Quot smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldAlternant.lean#L308-L309
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldAlternant.lean#L308-L309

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

theorem GroundTheory.Automorphic.Spherical.altQuot_smul (c : ℂ) (p : LaurentRing n) : altQuot (c • p) = c • altQuot p := by sorry
