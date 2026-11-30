-- Prove2me | Theorems.hex_9f.hex_9c.Thm_GroundTheory_Automorphic_exists_eq_algebraMap_of_aeval_eq_zero
-- name    : GroundTheory.Automorphic.exists_eq_algebraMap_of_aeval_eq_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-24T23:34:15.073932+00:00
-- url     : https://prove2.me/theorems/9f9c0932-be32-4e26-9855-d2a51c4a9cfd
-- title:
--   Automorphic: exists eq algebra Map of aeval eq zero
-- statement:
--   The Automorphic construction uses the exists eq algebra Map of aeval eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SmoothRepSchur.lean#L28-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SmoothRepSchur.lean#L28-L66

import Mathlib
import Definitions.hex_1b.hex_88.Def_GroundTheory_AutomorphicForms_SmoothRep
import Definitions.hex_69.hex_7e.Def_GroundTheory_AutomorphicForms_SmoothRepSchur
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
open Polynomial Cardinal
variable {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ G V}

theorem GroundTheory.Automorphic.exists_eq_algebraMap_of_aeval_eq_zero [ρ.IsIrreducible]
    (φ : Representation.IntertwiningMap ρ ρ) {p : ℂ[X]} (hp : p ≠ 0) (hφ : aeval φ p = 0) :
    ∃ c : ℂ, φ = algebraMap ℂ (Representation.IntertwiningMap ρ ρ) c := by sorry
