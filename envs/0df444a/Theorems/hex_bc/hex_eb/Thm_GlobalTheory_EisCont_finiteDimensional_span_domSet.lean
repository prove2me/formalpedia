-- Prove2me | Theorems.hex_bc.hex_eb.Thm_GlobalTheory_EisCont_finiteDimensional_span_domSet
-- name    : GlobalTheory.EisCont.finiteDimensional_span_domSet
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T23:06:13.552832+00:00
-- url     : https://prove2.me/theorems/bceb6691-3cc1-5c60-a69c-e8bb944784b3
-- title:
--   Eis Cont: finite Dimensional span dom Set
-- statement:
--   The Eis Cont construction uses the finite Dimensional span dom Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/InducedKFiniteFiniteDimensional.lean#L73-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/InducedKFiniteFiniteDimensional.lean#L73-L84

import Mathlib
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ContinuesConst
import Definitions.hex_78.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InducedKFiniteFiniteDimensional
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal
open GlobalTheory.Doubling
noncomputable section
open GlobalTheory GlobalTheory.EisCont

theorem GlobalTheory.EisCont.finiteDimensional_span_domSet : ∀ (G : Type) [Group G] (P K : Subgroup G) (δ : P →* ℝ≥0) (χ : P →* Circle)
    (t : ℂ) (φ : G → ℂ), (∀ g : G, ∃ p : P, ∃ k ∈ K, g = p * k) → IsKFinite K φ →
    FiniteDimensional ℂ (Submodule.span ℂ (domSet δ K χ t φ)) := by sorry
