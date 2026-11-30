-- Prove2me | Theorems.hex_a0.hex_66.Thm_GroundTheory_Automorphic_Spherical_evalAt_hlFactor
-- name    : GroundTheory.Automorphic.Spherical.evalAt_hlFactor
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T15:32:53.858295+00:00
-- url     : https://prove2.me/theorems/a066fe2a-2251-5cf4-8b3c-6458b914e344
-- title:
--   Spherical: eval At hl Factor
-- statement:
--   The Spherical construction uses the eval At hl Factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldNormalization.lean#L139-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldNormalization.lean#L139-L143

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

theorem GroundTheory.Automorphic.Spherical.evalAt_hlFactor (w : Fin n → ℂˣ) (t : ℂ) :
    evalAt w (hlFactor n t) = ∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter
      (fun p => p.1 < p.2), ((w p.1 : ℂ) - t * w p.2) := by sorry
