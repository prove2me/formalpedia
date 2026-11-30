-- Prove2me | Theorems.hex_94.hex_11.Thm_GroundTheory_Automorphic_Spherical_antisymm_permAct
-- name    : GroundTheory.Automorphic.Spherical.antisymm_permAct
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T15:31:57.931878+00:00
-- url     : https://prove2.me/theorems/9411547e-bab1-5ffc-9a5f-67fd9ffc935d
-- title:
--   Spherical: antisymm perm Act
-- statement:
--   The Spherical construction uses the antisymm perm Act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldAlternant.lean#L33-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldAlternant.lean#L33-L40

import Mathlib
import Definitions.hex_56.hex_72.Def_GroundTheory_AutomorphicForms_MacdonaldRecursion
import Definitions.hex_e1.hex_8d.Def_GroundTheory_AutomorphicForms_MacdonaldAlternant
import Theorems.hex_af.hex_ac.Thm_GroundTheory_Automorphic_Spherical_DomLE_antisymm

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

theorem GroundTheory.Automorphic.Spherical.antisymm_permAct (τ : Equiv.Perm (Fin n)) (p : LaurentRing n) :
    antisymm n (permAct τ p) = Equiv.Perm.sign τ • antisymm n p := by sorry
