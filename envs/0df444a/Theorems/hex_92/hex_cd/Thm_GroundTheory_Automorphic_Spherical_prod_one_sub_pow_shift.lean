-- Prove2me | Theorems.hex_92.hex_cd.Thm_GroundTheory_Automorphic_Spherical_prod_one_sub_pow_shift
-- name    : GroundTheory.Automorphic.Spherical.prod_one_sub_pow_shift
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T15:32:54.897218+00:00
-- url     : https://prove2.me/theorems/92cdade0-15ee-5beb-944e-df8396f31f20
-- title:
--   Spherical: prod one sub pow shift
-- statement:
--   The Spherical construction uses the prod one sub pow shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldNormalization.lean#L217-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldNormalization.lean#L217-L224

import Mathlib
import Definitions.hex_e1.hex_8d.Def_GroundTheory_AutomorphicForms_MacdonaldAlternant
import Definitions.hex_72.hex_51.Def_GroundTheory_AutomorphicForms_MacdonaldNormalization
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

theorem GroundTheory.Automorphic.Spherical.prod_one_sub_pow_shift (t : ℂ) (m : ℕ) :
    (∏ k ∈ Finset.range m, (1 - t ^ (k + 2))) * (1 - t) =
      (1 - t ^ (m + 1)) * ∏ k ∈ Finset.range m, (1 - t ^ (k + 1)) := by sorry
