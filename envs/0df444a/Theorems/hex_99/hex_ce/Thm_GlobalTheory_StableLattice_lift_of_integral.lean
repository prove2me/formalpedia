-- Prove2me | Theorems.hex_99.hex_ce.Thm_GlobalTheory_StableLattice_lift_of_integral
-- name    : GlobalTheory.StableLattice.lift_of_integral
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:13:16.475575+00:00
-- url     : https://prove2.me/theorems/99ce6464-28e3-4cc4-bb41-c7b7a1e61ef7
-- title:
--   Stable Lattice: lift of integral
-- statement:
--   The Stable Lattice construction uses the lift of integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsConjIntegral.lean#L8-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsConjIntegral.lean#L8-L31

import Mathlib
import Definitions.hex_0e.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsConjIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Module
open GlobalTheory GlobalTheory.StableLattice

theorem GlobalTheory.StableLattice.lift_of_integral {O K : Type} [CommRing O] [Field K] [Algebra O K]
    (hinj : Function.Injective (algebraMap O K)) {Γ : Type} [Group Γ] {n : ℕ}
    (φ : Γ →* GL (Fin n) K)
    (h : ∀ g i j, ((φ g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) i j ∈ (algebraMap O K).range) :
    ∃ r : Γ →* GL (Fin n) O, ∀ g, Matrix.GeneralLinearGroup.map (algebraMap O K) (r g) = φ g := by sorry
