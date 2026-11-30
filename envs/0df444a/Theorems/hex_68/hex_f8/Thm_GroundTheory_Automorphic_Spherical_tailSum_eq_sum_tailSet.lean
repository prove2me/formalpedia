-- Prove2me | Theorems.hex_68.hex_f8.Thm_GroundTheory_Automorphic_Spherical_tailSum_eq_sum_tailSet
-- name    : GroundTheory.Automorphic.Spherical.tailSum_eq_sum_tailSet
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T15:27:23.236861+00:00
-- url     : https://prove2.me/theorems/68f8b285-0525-5606-bff3-397f14be7f7f
-- title:
--   Spherical: tail Sum eq sum tail Set
-- statement:
--   The Spherical construction uses the tail Sum eq sum tail Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldRecursion.lean#L129-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldRecursion.lean#L129-L132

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

theorem GroundTheory.Automorphic.Spherical.tailSum_eq_sum_tailSet (f : Fin n → ℤ) {m : ℕ} (hm : m ≤ n) :
    tailSum f hm = ∑ i ∈ tailSet hm, f i := by sorry
