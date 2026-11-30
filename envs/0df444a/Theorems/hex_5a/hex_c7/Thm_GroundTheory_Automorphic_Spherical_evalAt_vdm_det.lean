-- Prove2me | Theorems.hex_5a.hex_c7.Thm_GroundTheory_Automorphic_Spherical_evalAt_vdm_det
-- name    : GroundTheory.Automorphic.Spherical.evalAt_vdm_det
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T15:32:53.528074+00:00
-- url     : https://prove2.me/theorems/5ac7ce1d-2797-58d6-9e64-4ad1791cdd5e
-- title:
--   Spherical: eval At vdm det
-- statement:
--   The Spherical construction uses the eval At vdm det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldNormalization.lean#L157-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldNormalization.lean#L157-L164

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

theorem GroundTheory.Automorphic.Spherical.evalAt_vdm_det (w : Fin n → ℂˣ) :
    evalAt w vdm.det = (Matrix.vandermonde fun i => (w i : ℂ)).det := by sorry
