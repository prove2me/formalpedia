-- Prove2me | Theorems.hex_8d.hex_6c.Thm_GroundTheory_Automorphic_Spherical_altQuot_eq_zero_of_swap
-- name    : GroundTheory.Automorphic.Spherical.altQuot_eq_zero_of_swap
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T15:31:56.672194+00:00
-- url     : https://prove2.me/theorems/8d6c7c22-be14-5cad-9fb1-fc9e0eda45d9
-- title:
--   Spherical: alt Quot eq zero of swap
-- statement:
--   The Spherical construction uses the alt Quot eq zero of swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldAlternant.lean#L317-L319
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldAlternant.lean#L317-L319

import Mathlib
import Definitions.hex_56.hex_72.Def_GroundTheory_AutomorphicForms_MacdonaldRecursion
import Definitions.hex_e1.hex_8d.Def_GroundTheory_AutomorphicForms_MacdonaldAlternant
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

theorem GroundTheory.Automorphic.Spherical.altQuot_eq_zero_of_swap {i j : Fin n} (hij : i ≠ j) {p : LaurentRing n}
    (h : permAct (Equiv.swap i j) p = p) : altQuot p = 0 := by sorry
