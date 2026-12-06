-- Prove2me | Theorems.hex_b7.hex_f0.Thm_GlobalTheory_ArcQ_FrAgree_theta_move
-- name    : GlobalTheory.ArcQ.FrAgree.theta_move
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:54:12.424606+00:00
-- url     : https://prove2.me/theorems/b7f0a099-6a6e-5e9c-af7d-169a8515ebbd
-- title:
--   Fr Agree: theta move
-- statement:
--   The Fr Agree construction uses the theta move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/IsLocalRingThick.lean#L210-L323
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/IsLocalRingThick.lean#L210-L323

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_c2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSecPull
import Definitions.hex_38.hex_38.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpandsAtTransport
import Definitions.hex_94.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ModelChartLiftCoordsGeneratorIndep
import Definitions.hex_70.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueThetaOfStatement
import Definitions.hex_9e.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsLocalRingThick
import Theorems.hex_4d.hex_d5.Thm_GlobalTheory_ArcPull_IsFibreIso_fam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.ArcQ GlobalTheory.ArcQ.FrAgree
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR hiding gw
open Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ
open scoped CategoryTheory.Obj
variable {R R₀ : Type} [CommRing R] [IsDomain R] [CommRing R₀] [IsDomain R₀] {I : Ideal R} {D D' : DegData R I}
  {A A' : PolAV (Sp (FractionRing R))} {G G' : Over (Sp R)} [GrpObj G] [IsCommMonObj G] [GrpObj G'] [IsCommMonObj G']
set_option maxHeartbeats 1600000

theorem GlobalTheory.ArcQ.FrAgree.theta_move (U : UnifPre I D A G) (U' : UnifPre I D' A' G') {D₀ : DegPre R₀} {f : Sp R ⟶ Sp R₀}
    {φ : D.toPre.P.A.left ⟶ D₀.P.A.left} {φ' : D'.toPre.P.A.left ⟶ D₀.P.A.left}
    (gp : IsGrpPullback D.toPre.P.A D₀.P.A f φ) (gp' : IsGrpPullback D'.toPre.P.A D₀.P.A f φ')
    (w : LB.Iso D.toPre.P.L (D₀.P.L.pull φ)) (w' : LB.Iso D'.toPre.P.L (D₀.P.L.pull φ')) (hw : w.IsGen) (hw' : w'.IsGen)
    (e : D₀.X ≃+ D.toPre.X) (e' : D₀.X ≃+ D'.toPre.X)
    (hc : ∀ y, (D.toPre.c (e y)).left ≫ φ = f ≫ (D₀.c y).left)
    (hc' : ∀ y, (D'.toPre.c (e' y)).left ≫ φ' = f ≫ (D₀.c y).left) (ψ : G ⟶ G')
    (wL : LB.Iso U.LG.L (U'.LG.L.pull ψ.left)) (hwL : wL.IsGen)
    (hlev : ∀ (n : ℕ) (ψn : (thickObj R I n G).left ⟶ (thickObj R I n G').left),
      ψn = ((Over.pullback (thick R I n)).map ψ).left →
      ((U.gt n).pG.left ≫ φ = ψn ≫ (U'.gt n).pG.left ≫ φ') ∧
      ∀ (A : Type) [CommRing A] [IsLocalRing A] (v : Sp A ⟶ (thickObj R I n G).left),
        (∀ (x : D₀.X) (pt₀ : Fin 4 → (Sp A ⟶ D₀.P.A.left)) (t₀ : LB.Gen (LB.LinComb D₀.P.L pt₀ Oinvε)),
          t₀.IsGen → GenRelR w (LB.pullGen _ _ _ ((U.gt n).t (e x)) v) t₀ →
          GenRelR w' (LB.pullGen _ _ _ ((U'.gt n).t (e' x)) (v ≫ ψn)) t₀) ∧
        ∀ (j₀ : D₀.P.L.ι) (jM : D.toPre.P.L.ι) (jM' : D'.toPre.P.L.ι) (jL : U.LG.L.ι) (jL' : U'.LG.L.ι),
          ⊤ ≤ (v ≫ (U.gt n).pG.left) ⁻¹ᵁ (LB.div (D₀.P.L.pull φ) D.toPre.P.L).U (fun _ => j₀, jM) →
          ⊤ ≤ (v ≫ ψn ≫ (U'.gt n).pG.left) ⁻¹ᵁ (LB.div (D₀.P.L.pull φ') D'.toPre.P.L).U (fun _ => j₀, jM') →
          ⊤ ≤ (v ≫ (fstG I n G).left) ⁻¹ᵁ (LB.div (U'.LG.L.pull ψ.left) U.LG.L).U (fun _ => jL', jL) →
          valR (v ≫ (U.gt n).pG.left) _ (w.s (fun _ => j₀, jM)).val *
              valR v _ ((U.w n).s (fun _ => jM, fun _ => jL)).val =
            valR (v ≫ ψn ≫ (U'.gt n).pG.left) _ (w'.s (fun _ => j₀, jM')).val *
              valR (v ≫ ψn) _ ((U'.w n).s (fun _ => jM', fun _ => jL')).val *
              valR (v ≫ (fstG I n G).left) _ (wL.s (fun _ => jL', jL)).val)
    (th : D₀.P.L.Sec) (σ' : H0 U'.LG.L 1) (fam' : ∀ x, D'.toPre.SecB 1 x) (θ' : LB.Sec U'.LG.L)
    (hE : ∀ n, U'.ExpandsAt n 1 σ' fam') (h0 : ZeroTerm D'.toPre w' th 0 (fam' 0)) (hσ : SectionOfLineBundleOne σ' θ') :
    ∃ (σ : H0 U.LG.L 1) (fam : ∀ x, D.toPre.SecB 1 x) (θ : LB.Sec U.LG.L), (∀ n, U.ExpandsAt n 1 σ fam) ∧
      ZeroTerm D.toPre w th 0 (fam 0) ∧ SectionOfLineBundleOne σ θ ∧
      ∀ (Z : Scheme.{0}) (r : Z ⟶ G.left) (z : Z) j k, ψ.left (r z) ∈ U'.LG.L.U j → r z ∈ U.LG.L.U k →
        gs (r ≫ ψ.left) z _ (θ'.f j) = (gw wL r z j k).val * gs r z _ (θ.f k) := by sorry
