-- Prove2me | Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
-- name    : GlobalTheory.Specialise.Specializes.change
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:15:47.945947+00:00
-- url     : https://prove2.me/theorems/5db42fa3-3090-417c-a30e-5506e418936d
-- title:
--   Specializes: change
-- statement:
--   The Specializes construction uses the change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsUniqueSpecializes.lean#L388-L405
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsUniqueSpecializes.lean#L388-L405

import Mathlib
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Definitions.hex_2b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueSpecializes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Specialise
open GlobalTheory.Points GlobalTheory.AmpleSpan
variable {R K C : Type} [CommRing R] [Field K] [Field C] {i : R →+* K} {X S : Scheme.{0}}
variable {hi : Function.Injective i} {ev : R →+* C} {p : X ⟶ S} {b : Sp R ⟶ S} {x : Sp K ⟶ X} {y : Sp C ⟶ X}

theorem GlobalTheory.Specialise.Specializes.change (h : Specializes hi ev p b x y) {R' K' C' : Type} [CommRing R'] [Field K'] [Field C']
    {i' : R' →+* K'} (hi' : Function.Injective i') (ev' : R' →+* C') (ρ : R →+* R') (κ : K →+* K') (γ : C →+* C')
    (hκ : ∀ a, i' (ρ a) = κ (i a)) (hγ : ∀ a, ev' (ρ a) = γ (ev a)) :
    Specializes hi' ev' p (spMap ρ ≫ b) (spMap κ ≫ x) (spMap γ ≫ y) := by sorry
