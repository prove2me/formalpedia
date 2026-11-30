-- Prove2me | Theorems.hex_5d.hex_e5.Thm_GlobalTheory_LocStab_stab_of_root
-- name    : GlobalTheory.LocStab.stab_of_root
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:15:48.933341+00:00
-- url     : https://prove2.me/theorems/5de5be44-7f86-51c6-a8d6-5c8806614b73
-- title:
--   Loc Stab: stab of root
-- statement:
--   The Loc Stab construction uses the stab of root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FinrankLocalFieldEqCardDecompositionGroup.lean#L223-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FinrankLocalFieldEqCardDecompositionGroup.lean#L223-L241

import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_49.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FinrankLocalFieldEqCardDecompositionGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.MainNotions.N
open scoped Pointwise
open GlobalTheory GlobalTheory.LocStab
open Polynomial
variable {E : Type} [Field E] [NumberField E]
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.LocStab.stab_of_root (c : E →+* PadicAlgCl l) {α : E}
    (hα : IntermediateField.adjoin ℚ {α} = ⊤) (s : E ≃ₐ[ℚ] E)
    (v : HeightOneSpectrum (𝓞 E)) (hc : ∀ x : 𝓞 E, x ∈ v.asIdeal ↔ ‖c (x : E)‖ < 1)
    (hroot : aeval (c (s α)) (minpoly ℚ_[l] (c α)) = 0) :
    s • v.asIdeal = v.asIdeal := by sorry
