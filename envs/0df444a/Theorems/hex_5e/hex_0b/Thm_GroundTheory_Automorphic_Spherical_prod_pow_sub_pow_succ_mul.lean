-- Prove2me | Theorems.hex_5e.hex_0b.Thm_GroundTheory_Automorphic_Spherical_prod_pow_sub_pow_succ_mul
-- name    : GroundTheory.Automorphic.Spherical.prod_pow_sub_pow_succ_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T15:32:53.338922+00:00
-- url     : https://prove2.me/theorems/5e0b65d0-3dee-5845-8005-1b3286cb43fd
-- title:
--   Spherical: prod pow sub pow succ mul
-- statement:
--   The Spherical construction uses the prod pow sub pow succ mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldNormalization.lean#L226-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldNormalization.lean#L226-L247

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

theorem GroundTheory.Automorphic.Spherical.prod_pow_sub_pow_succ_mul (t : ℂ) (m : ℕ) :
    (∏ i ∈ Finset.range m, (t ^ i - t ^ (m + 1))) * (1 - t) =
      (1 - t ^ (m + 1)) * ∏ i ∈ Finset.range m, (t ^ i - t ^ m) := by sorry
