-- Prove2me | Theorems.hex_9b.hex_2c.Thm_GlobalTheory_ZH_FrameNorm_corr_val
-- name    : GlobalTheory.ZH.FrameNorm.corr_val
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:25:28.403453+00:00
-- url     : https://prove2.me/theorems/9b2ceedd-4bb3-5eef-a1b8-941ef4a4a679
-- title:
--   Frame Norm: corr val
-- statement:
--   The Frame Norm construction uses the corr val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsPosIsGreatestNormMulVecOnKer.lean#L63-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsPosIsGreatestNormMulVecOnKer.lean#L63-L73

import Mathlib
import Definitions.hex_0c.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ValUnitNeZero
import Definitions.hex_b3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitWeightZeroIntegralCoordsStatement
import Definitions.hex_08.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveModel
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_d2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormConstSec
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fe.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPosIsGreatestNormMulVecOnKer
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
open GlobalTheory.ZH.FrameNorm
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.FrameNorm
open CrdCalc
variable {C : Type} [Field C] {X Y : Scheme.{0}}

theorem GlobalTheory.ZH.FrameNorm.corr_val {L : LB X} {I I' : Type} [Fintype I] [Fintype I'] {φ : I → (Y ⟶ X)} {ε : I → ℤ}
    {φ' : I' → (Y ⟶ X)} {ε' : I' → ℤ} {t : LB.Gen (LB.LinComb L φ ε)} {t' : LB.Gen (LB.LinComb L φ' ε')}
    (h : LB.Gen.Corr L φ ε φ' ε' t t') (x : Sp C ⟶ Y) (Jc : (Y ⟶ X) → L.ι)
    (hφ : ∀ k, ⊤ ≤ (x ≫ φ k) ⁻¹ᵁ L.U (Jc (φ k))) (hφ' : ∀ k, ⊤ ≤ (x ≫ φ' k) ⁻¹ᵁ L.U (Jc (φ' k))) :
    valR x (LB.wchart L φ fun k => Jc (φ k)) (t.s fun k => Jc (φ k)).val =
      valR x (LB.wchart L φ' fun k => Jc (φ' k)) (t'.s fun k => Jc (φ' k)).val := by sorry
