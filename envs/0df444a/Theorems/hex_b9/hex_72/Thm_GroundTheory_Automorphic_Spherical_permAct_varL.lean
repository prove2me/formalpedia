-- Prove2me | Theorems.hex_b9.hex_72.Thm_GroundTheory_Automorphic_Spherical_permAct_varL
-- name    : GroundTheory.Automorphic.Spherical.permAct_varL
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T15:31:58.045928+00:00
-- url     : https://prove2.me/theorems/b972e50b-6ee6-55f6-8040-7305030e1b32
-- title:
--   Spherical: perm Act var L
-- statement:
--   The Spherical construction uses the perm Act var L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldAlternant.lean#L395-L399
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldAlternant.lean#L395-L399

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

theorem GroundTheory.Automorphic.Spherical.permAct_varL (σ : Equiv.Perm (Fin n)) (a : Fin n) : permAct σ (varL a) = varL (σ a) := by sorry
