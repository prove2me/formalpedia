-- Prove2me | Theorems.hex_61.hex_fc.Thm_GlobalTheory_ZJ_TestNorm_gen_wv_eq
-- name    : GlobalTheory.ZJ.TestNorm.gen_wv_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:30:34.42397+00:00
-- url     : https://prove2.me/theorems/61fc8d39-8c57-5ee4-868c-e958d1a87129
-- title:
--   Test Norm: gen wv eq
-- statement:
--   The Test Norm construction uses the gen wv eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsIsRigNorm.lean#L99-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsIsRigNorm.lean#L99-L156

import Mathlib
import Definitions.hex_ac.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_Biextensions_CubicalExtendsSt
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_72.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsInverseExtensionProperClosure
import Definitions.hex_2f.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyThetaExtensionTest
import Definitions.hex_69.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UnEqOfFineCharts
import Definitions.hex_c6.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsRigNorm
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
open GlobalTheory.ZJ
noncomputable section
open GlobalTheory GlobalTheory.ZJ GlobalTheory.ZJ.TestNorm
open CubeGen
variable {p : ℕ} [Fact p.Prime]
variable {H HK A : Scheme.{0}} {M : LB H} {L : LB A} {j : HK ⟶ H} {φ : HK ⟶ A}
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {K : Type} [Field K]
  [Algebra V K] [IsFractionRing V K]

theorem GlobalTheory.ZJ.TestNorm.gen_wv_eq (hM : M.IsLB) (hL : L.IsLB) {w : LB.Iso (L.pull φ) (M.pull j)} (hw : w.IsGen)
    {Y YK B : Scheme.{0}} {f : Y ⟶ Sp V} [Smooth f] [GeometricallyIntegral f] {i : YK ⟶ Y} {fK : YK ⟶ Sp K}
    (hK : IsPullback i fK f (spMap (algebraMap V K))) (e : Sp V ⟶ Y) (he : e ≫ f = 𝟙 _)
    {I : Type} [Fintype I] (α : I → (Y ⟶ H)) (ψ : I → (YK ⟶ HK)) (β : I → (B ⟶ A)) (Φ : YK ⟶ B)
    (h₁ : ∀ k, ψ k ≫ j = i ≫ α k) (h₂ : ∀ k, ψ k ≫ φ = Φ ≫ β k) {ε : I → ℤ} {t : LB.Gen (LB.LinComb L β ε)}
    (ht : t.IsGen) {c c' : Sp (OO p) ⟶ Y} {q q' : Sp (PadicAlgCl p) ⟶ YK} (hc : q ≫ i = gPt p ≫ c)
    (hc' : q' ≫ i = gPt p ≫ c') (h : c ≫ f = c' ≫ f) {a a' : I → M.ι} {b b' : I → L.ι}
    (ha : ∀ k, (c ≫ α k) (cPt p) ∈ M.U (a k)) (ha' : ∀ k, (c' ≫ α k) (cPt p) ∈ M.U (a' k))
    (hb : ∀ k, ((q ≫ Φ) ≫ β k) (z₀ p) ∈ L.U (b k)) (hb' : ∀ k, ((q' ≫ Φ) ≫ β k) (z₀ p) ∈ L.U (b' k)) :
    un p (gm (q ≫ Φ) (z₀ p) (LB.wchart L β b) (t.s b)) * ∏ k, wv w (q ≫ ψ k) (a k) (b k) ^ ε k =
      un p (gm (q' ≫ Φ) (z₀ p) (LB.wchart L β b') (t.s b')) * ∏ k, wv w (q' ≫ ψ k) (a' k) (b' k) ^ ε k := by sorry
