-- Prove2me | Theorems.hex_b0.hex_4e.Thm_GroundTheory_Automorphic_Spherical_exists_antisymm_hlFactor_eq
-- name    : GroundTheory.Automorphic.Spherical.exists_antisymm_hlFactor_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T15:32:53.878426+00:00
-- url     : https://prove2.me/theorems/b04e145b-2676-5f23-b3c5-69993d9ad004
-- title:
--   Spherical: exists antisymm hl Factor eq
-- statement:
--   The Spherical construction uses the exists antisymm hl Factor eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldNormalization.lean#L114-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldNormalization.lean#L114-L131

import Mathlib
import Definitions.hex_e1.hex_8d.Def_GroundTheory_AutomorphicForms_MacdonaldAlternant
import Definitions.hex_72.hex_51.Def_GroundTheory_AutomorphicForms_MacdonaldNormalization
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

theorem GroundTheory.Automorphic.Spherical.exists_antisymm_hlFactor_eq (t : ℂ) :
    ∃ c : ℂ, antisymm n (hlFactor n t) = c • alternant (staircase n) := by sorry
