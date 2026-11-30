-- Prove2me | Theorems.hex_69.hex_7e.Thm_GroundTheory_Automorphic_Spherical_tailSum_add
-- name    : GroundTheory.Automorphic.Spherical.tailSum_add
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T15:27:29.334018+00:00
-- url     : https://prove2.me/theorems/697e61ac-a972-5c1c-8fb0-f8f000e465bb
-- title:
--   Spherical: tail Sum add
-- statement:
--   The Spherical construction uses the tail Sum add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldRecursion.lean#L134-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldRecursion.lean#L134-L136

import Mathlib
import Definitions.hex_ea.hex_ec.Def_GroundTheory_AutomorphicForms_SatakeTriangular
import Definitions.hex_56.hex_72.Def_GroundTheory_AutomorphicForms_MacdonaldRecursion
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
open Finset
variable {n : ℕ}

theorem GroundTheory.Automorphic.Spherical.tailSum_add (f g : Fin n → ℤ) {m : ℕ} (hm : m ≤ n) :
    tailSum (f + g) hm = tailSum f hm + tailSum g hm := by sorry
