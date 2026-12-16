-- Prove2me | Theorems.hex_a0.hex_d4.Thm_GlobalTheory_Poinc_FinPts_point_unique
-- name    : GlobalTheory.Poinc.FinPts.point_unique
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T09:51:33.32087+00:00
-- url     : https://prove2.me/theorems/a0d4a149-1c9d-5043-a86b-865b6ffff81a
-- title:
--   Fin Pts: point unique
-- statement:
--   The Fin Pts construction uses the point unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralClosureStalkFibre.lean#L301-L310
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralClosureStalkFibre.lean#L301-L310

import Mathlib
import Definitions.hex_b6.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabRange
import Definitions.hex_9b.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeOfRingOnEqNonunitsAtPointStatement
import Definitions.hex_43.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelAffinePointEqOfInverseMemIffStatement
import Definitions.hex_80.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFractionRingOnOfMemModelLocalRingStatement
import Definitions.hex_03.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingOnPreimageIntegralOfFiniteModelMapStatement
import Definitions.hex_c9.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralClosureStalkFibre
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.FinPts
open GlobalTheory.Points RatModel
variable {o₁ Ω₁ o₂ Ω₂ : Type} [CommRing o₁] [Field Ω₁] [Algebra o₁ Ω₁] [CommRing o₂] [Field Ω₂] [Algebra o₂ Ω₂]
  [Algebra Ω₁ Ω₂] {M₁ : RatModel o₁ Ω₁} {M₂ : RatModel o₂ Ω₂} {q : M₂.Z ⟶ M₁.Z} {z₁ : M₁.Z}
  [Algebra (M₁.Z.presheaf.stalk z₁) Ω₂]

theorem GlobalTheory.Poinc.FinPts.point_unique (hF : IsFinite q) (hg : M₂.pt ≫ q = spMap (algebraMap Ω₁ Ω₂) ≫ M₁.pt)
    (halg : ∀ x, algebraMap (M₁.Z.presheaf.stalk z₁) Ω₂ x = algebraMap Ω₁ Ω₂ (M₁.stalkHom z₁ x))
    {z₂ z₂' : M₂.Z} (h₂ : q z₂ = z₁) (h₂' : q z₂' = z₁)
    (h : ∀ b : integralClosure (M₁.Z.presheaf.stalk z₁) Ω₂, (b : Ω₂)⁻¹ ∈ M₂.O z₂ ↔ (b : Ω₂)⁻¹ ∈ M₂.O z₂') :
    z₂ = z₂' := by sorry
