-- Prove2me | Theorems.hex_84.hex_64.Thm_GroundTheory_Automorphic_Spherical_coeff_prod_ne_zero
-- name    : GroundTheory.Automorphic.Spherical.coeff_prod_ne_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T15:32:54.085252+00:00
-- url     : https://prove2.me/theorems/8464ad78-f501-577b-a480-78604f24c578
-- title:
--   Spherical: coeff prod ne zero
-- statement:
--   The Spherical construction uses the coeff prod ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldNormalization.lean#L66-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldNormalization.lean#L66-L104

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

theorem GroundTheory.Automorphic.Spherical.coeff_prod_ne_zero (t : ℂ) (s : Finset (Fin n × Fin n)) :
    ∀ ν, (∏ p ∈ s, (varL p.1 - t • varL p.2) : LaurentRing n).coeff ν ≠ 0 →
      ∀ i, 0 ≤ ν i ∧ ν i ≤ (s.filter (fun p => p.1 = i ∨ p.2 = i)).card := by sorry
