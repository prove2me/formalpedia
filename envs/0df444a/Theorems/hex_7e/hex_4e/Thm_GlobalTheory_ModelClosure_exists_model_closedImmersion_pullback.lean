-- Prove2me | Theorems.hex_7e.hex_4e.Thm_GlobalTheory_ModelClosure_exists_model_closedImmersion_pullback
-- name    : GlobalTheory.ModelClosure.exists_model_closedImmersion_pullback
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:19:33.121142+00:00
-- url     : https://prove2.me/theorems/7e4e2e19-dc47-5059-9b17-b2effaeb2bec
-- title:
--   Model Closure: exists model closed Immersion pullback
-- statement:
--   The Model Closure construction uses the exists model closed Immersion pullback property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModelProductClosedImmersion.lean#L67-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModelProductClosedImmersion.lean#L67-L118

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_5a.hex_55.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_FlatImageOfOverFractionFieldOfValuationRing
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_6e.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelProductClosedImmersion
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
open GlobalTheory GlobalTheory.ModelClosure

theorem GlobalTheory.ModelClosure.exists_model_closedImmersion_pullback : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (B B₁ B₂ : GlobalTheory.Vert.Model O) (f₁ : GlobalTheory.Vert.Model.Hom B₁ B) (f₂ : GlobalTheory.Vert.Model.Hom B₂ B),
    ∃ (Z : GlobalTheory.Vert.Model O) (h₁ : GlobalTheory.Vert.Model.Hom Z B₁) (h₂ : GlobalTheory.Vert.Model.Hom Z B₂)
      (w : h₁.f ≫ f₁.f = h₂.f ≫ f₂.f), IsClosedImmersion (pullback.lift h₁.f h₂.f w) := by sorry
