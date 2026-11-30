-- Prove2me | Theorems.hex_cf.hex_b5.Thm_GroundTheory_Automorphic_Spherical_mem_tailSet
-- name    : GroundTheory.Automorphic.Spherical.mem_tailSet
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T15:27:32.011283+00:00
-- url     : https://prove2.me/theorems/cfb53add-787f-52bc-87e7-fe1d43de8ee5
-- title:
--   Spherical: mem tail Set
-- statement:
--   The Spherical construction uses the mem tail Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldRecursion.lean#L121-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldRecursion.lean#L121-L127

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

theorem GroundTheory.Automorphic.Spherical.mem_tailSet {m : ℕ} (hm : m ≤ n) {i : Fin n} : i ∈ tailSet hm ↔ n - m ≤ (i : ℕ) := by sorry
