-- Prove2me | Theorems.hex_9d.hex_d3.Thm_GlobalTheory_ThetaTranslate_cross_valF
-- name    : GlobalTheory.ThetaTranslate.cross_valF
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:31:30.288103+00:00
-- url     : https://prove2.me/theorems/9dd307a5-4b92-566d-ad93-244226b6b5e4
-- title:
--   Theta Translate: cross val F
-- statement:
--   The Theta Translate construction uses the cross val F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ToFSurjectiveFractionRing.lean#L84-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ToFSurjectiveFractionRing.lean#L84-L108

import Mathlib
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_e0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCommonField
import Definitions.hex_94.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExpansionBijectiveOverFields
import Definitions.hex_c1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstFamComponentsBasisExpansion
import Definitions.hex_40.hex_55.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorsionEqOneOfTranslationKeepsRatios
import Definitions.hex_75.hex_be.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsGenOfSection
import Definitions.hex_ed.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ToFSurjectiveFractionRing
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  TopologicalSpace NumberField
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ThetaTranslate
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.FieldBaseChange GlobalTheory.ConstFam GlobalTheory.ThetaScalar
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : LB A.left} {k : ℤ}
variable {F : Type} [Field F] {t : Sp F ⟶ S}

theorem GlobalTheory.ThetaTranslate.cross_valF (hL : L.IsLB) [IsCommMonObj A] (θ : ThetaGrp A L k (Over.mk t))
    {s₁ s₂ s₁' s₂' : LB.Sec (LPow A L k (Over.mk t))} (h₁ : ActVal θ s₁ s₁') (h₂ : ActVal θ s₂ s₂')
    (z : Over.mk t ⟶ A) (a b : Fin 1 → L.ι)
    (ha : ⊤ ≤ (ptSecT A (z * θ.pt)).left ⁻¹ᵁ (LPow A L k (Over.mk t)).U a)
    (hb : ⊤ ≤ (ptSecT A z).left ⁻¹ᵁ (LPow A L k (Over.mk t)).U b) :
    valF (F := F) (ptSecT A (z * θ.pt)).left _ (s₁.f a) * valF (F := F) (ptSecT A z).left _ (s₂'.f b) =
      valF (F := F) (ptSecT A (z * θ.pt)).left _ (s₂.f a) * valF (F := F) (ptSecT A z).left _ (s₁'.f b) := by sorry
