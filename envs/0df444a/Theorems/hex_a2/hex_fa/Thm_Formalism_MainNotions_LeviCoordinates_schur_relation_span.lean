-- Prove2me | Theorems.hex_a2.hex_fa.Thm_Formalism_MainNotions_LeviCoordinates_schur_relation_span
-- name    : Formalism.MainNotions.LeviCoordinates.schur_relation_span
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:23:42.179344+00:00
-- url     : https://prove2.me/theorems/a2faf955-91a6-521e-a341-d2ca1c8c5e76
-- title:
--   Levi Coordinates: schur relation span
-- statement:
--   The Levi Coordinates construction uses the schur relation span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/SchurRelationAddSecond.lean#L86-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/SchurRelationAddSecond.lean#L86-L100

import Definitions.hex_b0.hex_11.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_PjFdegAllPos
import Definitions.hex_31.hex_c9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_SchurRelationAddSecond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
variable {G : Type} [MeasurableSpace G] (μ : Measure G) {Hs : Type} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs]
  (σ : G → (Hs →L[ℂ] Hs)) (d : ℝ)
variable {μ σ d}

theorem Formalism.MainNotions.LeviCoordinates.schur_relation_span {S : Set Hs} {x' y' : Hs} (hS : ∀ a ∈ S, ∀ b ∈ S, pj_Q μ σ d a b x' y') :
    ∀ x ∈ Submodule.span ℂ S, ∀ y ∈ Submodule.span ℂ S, pj_Q μ σ d x y x' y' := by sorry
