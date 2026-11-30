-- Prove2me | Theorems.hex_90.hex_2d.Thm_GroundTheory_Automorphic_Spherical_exists_ascent
-- name    : GroundTheory.Automorphic.Spherical.exists_ascent
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T15:27:23.179163+00:00
-- url     : https://prove2.me/theorems/902d7c2d-9937-5a6f-98c2-cd82215c9bdf
-- title:
--   Spherical: exists ascent
-- statement:
--   The Spherical construction uses the exists ascent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldRecursion.lean#L31-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldRecursion.lean#L31-L46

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

theorem GroundTheory.Automorphic.Spherical.exists_ascent {l : Fin n → ℤ} (hl : Antitone l) {S : Finset (Fin n)}
    (h : ¬ Antitone (l + lamS S)) :
    ∃ i j : Fin n, (j : ℕ) = i + 1 ∧ l i = l j ∧ i ∉ S ∧ j ∈ S := by sorry
