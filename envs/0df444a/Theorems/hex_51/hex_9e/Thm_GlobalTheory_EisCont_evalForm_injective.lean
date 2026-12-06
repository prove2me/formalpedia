-- Prove2me | Theorems.hex_51.hex_9e.Thm_GlobalTheory_EisCont_evalForm_injective
-- name    : GlobalTheory.EisCont.evalForm_injective
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T23:06:46.409281+00:00
-- url     : https://prove2.me/theorems/519e0ec1-fb37-5725-8b62-844f3c0eb85f
-- title:
--   Eis Cont: eval Form injective
-- statement:
--   The Eis Cont construction uses the eval Form injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/InducedKFiniteFiniteDimensional.lean#L64-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/InducedKFiniteFiniteDimensional.lean#L64-L71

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

theorem GlobalTheory.EisCont.evalForm_injective {G : Type} [Group G] {P : Subgroup G} (δ : P →* ℝ≥0) (K : Subgroup G) (χ : P →* Circle)
    (t : ℂ) (φ : G → ℂ) (hPK : ∀ g : G, ∃ p : P, ∃ k ∈ K, g = p * k) : Function.Injective (evalForm δ K χ t φ) := by sorry
