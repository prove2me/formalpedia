-- Prove2me | Theorems.hex_83.hex_b7.Thm_GroundTheory_Automorphic_Spherical_strictMono_of_forall_succ_lt
-- name    : GroundTheory.Automorphic.Spherical.strictMono_of_forall_succ_lt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T15:32:53.791664+00:00
-- url     : https://prove2.me/theorems/83b732c0-c460-5198-99d2-861b78253063
-- title:
--   Spherical: strict Mono of forall succ lt
-- statement:
--   The Spherical construction uses the strict Mono of forall succ lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldNormalization.lean#L166-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldNormalization.lean#L166-L177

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

theorem GroundTheory.Automorphic.Spherical.strictMono_of_forall_succ_lt {f : Fin n → Fin n}
    (h : ∀ i j : Fin n, (j : ℕ) = i + 1 → f i < f j) : StrictMono f := by sorry
