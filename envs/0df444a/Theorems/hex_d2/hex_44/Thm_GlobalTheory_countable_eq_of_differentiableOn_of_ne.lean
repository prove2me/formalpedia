-- Prove2me | Theorems.hex_d2.hex_44.Thm_GlobalTheory_countable_eq_of_differentiableOn_of_ne
-- name    : GlobalTheory.countable_eq_of_differentiableOn_of_ne
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:19:55.216836+00:00
-- url     : https://prove2.me/theorems/d24456e3-b488-48ec-8d52-9abcde86be14
-- title:
--   Global Theory: countable eq of differentiable On of ne
-- statement:
--   The Global Theory construction uses the countable eq of differentiable On of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsConstSubstitutionOfHolomorphicFamilies.lean#L6-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsConstSubstitutionOfHolomorphicFamilies.lean#L6-L24

import Mathlib
import Definitions.hex_c7.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConstSubstitutionOfHolomorphicFamilies
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory

theorem GlobalTheory.countable_eq_of_differentiableOn_of_ne {g : ℕ} {U : Set ℂ} {f f' : ℂ → Fin g → ℂ}
    (hU : IsOpen U) (hc : IsPreconnected U) (hf : DifferentiableOn ℂ f U)
    (hf' : DifferentiableOn ℂ f' U) (hne : ¬ Set.EqOn f f' U) :
    {w | w ∈ U ∧ f w = f' w}.Countable := by sorry
