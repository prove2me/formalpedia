-- Prove2me | Theorems.hex_a4.hex_c3.Thm_GlobalTheory_ArcOfModel_psi_weight_zero_linear_combination
-- name    : GlobalTheory.ArcOfModel.psi_weight_zero_linear_combination
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:18:29.330173+00:00
-- url     : https://prove2.me/theorems/a4c35bcf-1dd4-58f4-84f1-0703b17b0bb4
-- title:
--   Arc Of Model: psi weight zero linear combination
-- statement:
--   The Arc Of Model construction uses the psi weight zero linear combination property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/AnalyticTorusPointBaseEqHolUnifEx.lean#L509-L535
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/AnalyticTorusPointBaseEqHolUnifEx.lean#L509-L535

import Mathlib
import Definitions.hex_10.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBPull
import Definitions.hex_ca.hex_06.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_NonemptyGtAnOfToric
import Definitions.hex_4a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SectionsEquivAnArcTheta
import Definitions.hex_3f.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TraceFormTwistIsoOfPullback
import Definitions.hex_90.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPhiEqShift
import Definitions.hex_8c.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRingHomLift
import Definitions.hex_85.hex_81.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorusExtensionComplexPointsEqCharacters
import Definitions.hex_03.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_AnalyticTorusPointBaseEqHolUnifEx
import Theorems.hex_9a.hex_9e.Thm_GlobalTheory_ToricData_psi_weight_zero_linear_combination

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcOfModel
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open FrameValue ToricDict
open scoped CategoryTheory.Obj
variable [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ]
variable {O : Type} [CommRing O] [StarRing O] {A : AnArc O} {D : Out.DegPre ℂ} [Module O D.X] {ε : A.X ≃ₗ[O] D.X}
  {u : HolUnif D.P.A D.P.L A.gB} (lam : u.Λ = A.abelian₂) (ah : u.IsAH A.Hm fun l => A.chi ⟨l, lam.le l.2⟩)
  (rig : u.IsRig D.rig) (hct : ∀ x, u.ex (A.ct x) = D.c (ε x))
  (hψ : ∀ x, genVal u D.P.isLB (D.psi (ε x)) (Out.jFK (R := ℂ) ℂ) (fun _ => A.ct x) = A.psi x)
include ah rig hct hψ

theorem GlobalTheory.ArcOfModel.psi_weight_zero_linear_combination (oa : D.OAct O) {w : O} (hw : w + star w = 1) (hf : ∀ z, u.ex (A.F w z) = u.ex z ≫ oa.onB.act w)
    (hT : ∀ x, (A.psi x : ℂ) = eTwoPi (A.T x (w • x)))
    (t : LB.Gen (LB.LinComb D.P.L (K := Fin 4) ![(padd D.P.A (𝟙 _) (oa.onB.act w)).left, 𝟙 D.P.A.left,
      (oa.onB.act w).left, (toUnit D.P.A ≫ η[D.P.A]).left] ![1, -2, -1, 2])) (ht : t.IsGen)
    (h₀ : LB.Gen.Corr D.P.L _ _ _ _ (LB.pullGen D.P.L _ _ t (eSec D.P.A)) (LB.oneGen D.P.L)) : TraceFormTwistIso D oa w := by sorry
