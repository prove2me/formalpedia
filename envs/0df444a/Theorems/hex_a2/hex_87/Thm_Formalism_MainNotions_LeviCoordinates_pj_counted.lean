-- Prove2me | Theorems.hex_a2.hex_87.Thm_Formalism_MainNotions_LeviCoordinates_pj_counted
-- name    : Formalism.MainNotions.LeviCoordinates.pj_counted
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:30:18.113259+00:00
-- url     : https://prove2.me/theorems/a28791a1-8277-45e6-bdc7-348090434109
-- title:
--   Levi Coordinates: pj counted
-- statement:
--   The Levi Coordinates construction uses the pj counted property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/PjStarProj.lean#L132-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/PjStarProj.lean#L132-L201

import Definitions.hex_65.hex_43.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionConvolutionIdentity
import Definitions.hex_4a.hex_81.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_PjStarProj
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
open MeasureTheory
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.BridgeLemma
open Formalism.MainNotions.PlaceDegreeData (phA IsOpIntA)
variable {G1 : Type} {Hs L : Type} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

theorem Formalism.MainNotions.LeviCoordinates.pj_counted (σs : G1 → (Hs →L[ℂ] Hs)) (π1 : G1 → (L →L[ℂ] L)) (w0 : Hs) (P1 Re T : L →L[ℂ] L)
    (hP1 : IsStarProjection P1) (hRe : IsStarProjection Re) (hT1 : T = P1 ∘L Re) (hT2 : T = Re ∘L P1)
    (hrange : ((LinearMap.range (P1 : L →ₗ[ℂ] L) : Submodule ℂ L) : Set L) =
      {v | ∃ io : Hs →L[ℂ] L, (∀ g, io ∘L σs g = π1 g ∘L io) ∧ v = io w0})
    (hcomm : ∀ g, Re ∘L π1 g = π1 g ∘L Re)
    (hcyc : (Submodule.span ℂ (Set.range fun g => σs g w0)).topologicalClosure = ⊤)
    (Hm : Submodule ℂ (Hs →L[ℂ] L)) (hHm : ∀ Ψ, Ψ ∈ Hm ↔ ∀ g, Ψ ∘L σs g = π1 g ∘L Ψ) :
    IsStarProjection T ∧
      ∃ κ : (Hm.map ((ContinuousLinearMap.compL ℂ Hs L L Re) : (Hs →L[ℂ] L) →ₗ[ℂ] (Hs →L[ℂ] L))) ≃ₗ[ℂ]
          LinearMap.range (T : L →ₗ[ℂ] L),
        ∀ Φ, ((κ Φ : LinearMap.range (T : L →ₗ[ℂ] L)) : L) = (Φ : Hs →L[ℂ] L) w0 := by sorry
