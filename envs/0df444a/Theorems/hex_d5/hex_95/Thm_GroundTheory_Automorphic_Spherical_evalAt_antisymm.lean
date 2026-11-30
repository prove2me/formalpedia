-- Prove2me | Theorems.hex_d5.hex_95.Thm_GroundTheory_Automorphic_Spherical_evalAt_antisymm
-- name    : GroundTheory.Automorphic.Spherical.evalAt_antisymm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T15:32:53.982992+00:00
-- url     : https://prove2.me/theorems/d5955b70-78cc-561a-b79c-3723c613bec6
-- title:
--   Spherical: eval At antisymm
-- statement:
--   The Spherical construction uses the eval At antisymm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldNormalization.lean#L145-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldNormalization.lean#L145-L150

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

theorem GroundTheory.Automorphic.Spherical.evalAt_antisymm (w : Fin n → ℂˣ) (p : LaurentRing n) :
    evalAt w (antisymm n p) = ∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * evalAt (w ∘ σ) p := by sorry
