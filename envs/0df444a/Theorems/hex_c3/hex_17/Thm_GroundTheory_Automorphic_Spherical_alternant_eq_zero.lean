-- Prove2me | Theorems.hex_c3.hex_17.Thm_GroundTheory_Automorphic_Spherical_alternant_eq_zero
-- name    : GroundTheory.Automorphic.Spherical.alternant_eq_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T15:31:50.773465+00:00
-- url     : https://prove2.me/theorems/c317628d-6257-5581-98fb-7609950c9183
-- title:
--   Spherical: alternant eq zero
-- statement:
--   The Spherical construction uses the alternant eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldAlternant.lean#L66-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldAlternant.lean#L66-L76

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

theorem GroundTheory.Automorphic.Spherical.alternant_eq_zero {μ : Fin n → ℤ} {i j : Fin n} (hij : i ≠ j) (h : μ i = μ j) :
    alternant μ = 0 := by sorry
