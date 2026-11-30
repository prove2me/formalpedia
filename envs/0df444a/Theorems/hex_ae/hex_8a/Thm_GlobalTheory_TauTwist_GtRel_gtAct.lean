-- Prove2me | Theorems.hex_ae.hex_8a.Thm_GlobalTheory_TauTwist_GtRel_gtAct
-- name    : GlobalTheory.TauTwist.GtRel.gtAct
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:42:51.374734+00:00
-- url     : https://prove2.me/theorems/ae8af602-0858-5984-a86d-9f4f98530064
-- title:
--   Gt Rel: gt Act
-- statement:
--   The Gt Rel construction uses the gt Act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/QkRelQkScaleEquiv.lean#L136-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/QkRelQkScaleEquiv.lean#L136-L148

import Mathlib
import Definitions.hex_c6.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsScalarFormTraceForm
import Definitions.hex_22.hex_80.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_QkRelQkScaleEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TauTwist
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.TorusExt
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {ψ : PsiFam D} {hψ : ∀ χ, (ψ χ).IsGen}
  {F : Type} [Field F] [Algebra (FractionRing R) F]
attribute [local instance] gtGroup
open GlobalTheory.TauTwist.GtRel
variable {g g₁ g₂ g₃ : GtPtF D F} {g' g₁' g₂' g₃' : GtPtF (withPsi D ψ hψ) F} {a a₁ a₂ a₃ : D.X → Fˣ}

theorem GlobalTheory.TauTwist.GtRel.gtAct {O : Type} [CommRing O] [StarRing O] [Module O D.X] {oa : D.OAct O} {oa' : (withPsi D ψ hψ).OAct O}
    (ho : oa'.onB = oa.onB) {x : O} (h₁ : GtRel g₁ g₁' a₁) (h₂ : GtRel g₂ g₂' a₂) (ha : ∀ χ, a₂ χ = a₁ (star x • χ))
    (h : GtAct oa x g₁ g₂) : GtAct oa' x g₁' g₂' := by sorry
