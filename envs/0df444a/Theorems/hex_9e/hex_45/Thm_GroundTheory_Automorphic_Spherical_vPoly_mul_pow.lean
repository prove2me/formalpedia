-- Prove2me | Theorems.hex_9e.hex_45.Thm_GroundTheory_Automorphic_Spherical_vPoly_mul_pow
-- name    : GroundTheory.Automorphic.Spherical.vPoly_mul_pow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T15:32:53.975939+00:00
-- url     : https://prove2.me/theorems/9e453a8c-4f75-5d1e-8eb5-eea4702f4e85
-- title:
--   Spherical: v Poly mul pow
-- statement:
--   The Spherical construction uses the v Poly mul pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldNormalization.lean#L249-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldNormalization.lean#L249-L253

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

theorem GroundTheory.Automorphic.Spherical.vPoly_mul_pow (t : ℂ) (ht : t ≠ 1) (m : ℕ) :
    vPoly m t * (1 - t) ^ m = ∏ k ∈ Finset.range m, (1 - t ^ (k + 1)) := by sorry
