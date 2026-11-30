-- Prove2me | Theorems.hex_81.hex_e3.Thm_GroundTheory_Automorphic_Spherical_alternant_comp
-- name    : GroundTheory.Automorphic.Spherical.alternant_comp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T15:32:53.542156+00:00
-- url     : https://prove2.me/theorems/81e3aea9-87d9-57ee-a6c0-4032989e70b9
-- title:
--   Spherical: alternant comp
-- statement:
--   The Spherical construction uses the alternant comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldNormalization.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldNormalization.lean#L16-L22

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

theorem GroundTheory.Automorphic.Spherical.alternant_comp (μ : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) :
    alternant (μ ∘ σ) = Equiv.Perm.sign σ • alternant μ := by sorry
