-- Prove2me | Theorems.hex_66.hex_7c.Thm_GlobalTheory_TauTwist_QkRel_qkAdd_iff
-- name    : GlobalTheory.TauTwist.QkRel.qkAdd_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:42:55.223185+00:00
-- url     : https://prove2.me/theorems/667ce21b-c0ac-5645-9b74-7cc6c62dee59
-- title:
--   Qk Rel: qk Add iff
-- statement:
--   The Qk Rel construction uses the qk Add iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/QkRelQkScaleEquiv.lean#L235-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/QkRelQkScaleEquiv.lean#L235-L237

import Mathlib
import Definitions.hex_c6.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsScalarFormTraceForm
import Definitions.hex_22.hex_80.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_QkRelQkScaleEquiv
import Theorems.hex_c3.hex_e5.Thm_GlobalTheory_TorusExt_qkAdd_iff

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
variable {O : Type} [CommRing O] [StarRing O] [Module O D.X] {w : O} {t : D.X → D.X → (FractionRing R)ˣ} {k : ℕ}
  {r : D.X → D.X → Fˣ}
variable (hw : w + star w = 1) (ht : IsScalarForm O t) (hq : PsiRel D ψ fun y => t y (w • y)) (hr : IsRootForm O k t r)
open GlobalTheory.TauTwist.QkRel
variable {p₁ p₂ p₃ : QkPt D F k} {p₁' p₂' p₃' : QkPt (withPsi D ψ hψ) F k}
include hw ht hq hr

theorem GlobalTheory.TauTwist.QkRel.qkAdd_iff (h₁ : QkRel r p₁ p₁') (h₂ : QkRel r p₂ p₂') (h₃ : QkRel r p₃ p₃') :
    QkAdd p₁' p₂' p₃' ↔ QkAdd p₁ p₂ p₃ := by sorry
