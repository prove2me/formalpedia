-- Prove2me | Theorems.hex_6f.hex_cf.Thm_GroundTheory_Automorphic_Spherical_card_tailSet
-- name    : GroundTheory.Automorphic.Spherical.card_tailSet
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T15:27:32.255668+00:00
-- url     : https://prove2.me/theorems/6fcf6ac0-9ee2-5505-b1cf-ef7ae91c6ac2
-- title:
--   Spherical: card tail Set
-- statement:
--   The Spherical construction uses the card tail Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldRecursion.lean#L118-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldRecursion.lean#L118-L119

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

theorem GroundTheory.Automorphic.Spherical.card_tailSet {m : ℕ} (hm : m ≤ n) : (tailSet hm).card = m := by sorry
