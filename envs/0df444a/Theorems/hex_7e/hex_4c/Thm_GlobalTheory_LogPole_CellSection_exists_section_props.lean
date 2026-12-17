-- Prove2me | Theorems.hex_7e.hex_4c.Thm_GlobalTheory_LogPole_CellSection_exists_section_props
-- name    : GlobalTheory.LogPole.CellSection.exists_section_props
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:39:09.946478+00:00
-- url     : https://prove2.me/theorems/7e4c8a82-9de1-5c1f-9525-b158e85046e9
-- title:
--   Cell Section: exists section props
-- statement:
--   The Cell Section construction uses the exists section props property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBigCellSectionOverBasicOpenInterior.lean#L361-L390
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBigCellSectionOverBasicOpenInterior.lean#L361-L390

import Mathlib
import Definitions.hex_09.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBaseFrame
import Definitions.hex_3f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_P22
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameVectorIsCombinationEigenbasisFlagSpacePoint
import Definitions.hex_64.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BigCellFramedPointVectorsLowerTriangularEigenbas
import Definitions.hex_bb.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BigCellEigenbasisCombinationCoeffUnique
import Definitions.hex_9d.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BigCellPointEqOfBaseAndCellCoordinatesEq
import Definitions.hex_22.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBigCellSectionOverBasicOpenInterior
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CompHS
open GlobalTheory.FlagMod (ev frX frVec)
open GlobalTheory.FlagTan (psiSet HIx VIx TIx IsDef IsVert KSIso)
open ReciprocityTheory.ChartRestriction.G.PullbackSections (tv)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.LogPole
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LogPole GlobalTheory.LogPole.CellSection
open GlobalTheory.Reg GlobalTheory.FlagMod MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv mkT tanM_ext tv_mem actR)
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
variable (TF : TorFlag Xo c) {U : TF.Y.X.affineOpens} {n : ℕ} {e : (Σ τ : E →+* ℂ, Fin (Dw.mult τ)) ≃ Fin n}
  {v : Fin n → (Sp (DualNumber Γ(TF.Y.X, U.1)) ⟶ TF.Y.t.G.left)}
variable {TF} {Z : Comp Xo c} {hv : IsEigBasis TF U e v}
variable {W : (Y₀ TF.X Z).Opens} {k : TF.X.F.J}
  {L N : ∀ σ : E →+* ℂ, Matrix (Fin (Dw.mult σ)) (Fin (Dw.mult σ)) Γ(Y₀ TF.X Z, W)}

theorem GlobalTheory.LogPole.CellSection.exists_section_props (hv : IsEigBasis TF U e v) (hC : IsCell TF Z U e v W k L N) (a : Γ(TF.Y.X, U.1))
    (ha : TF.Y.X.basicOpen a ≤ LogKS.interior TF.Y ⊓ barComp TF.Y Z ⊓ (TF.X.F.M k).U)
    (hw : ∃ w : Y₀ TF.X Z, w ∈ W ∧ w ∈ U₀ TF.X Z ∧ toBase TF Z w ∈ TF.Y.X.basicOpen a) (A : Type) [CommRing A]
    [Algebra (MvPolynomial (VIx Dw) Γ(TF.Y.X, U.1)) A]
    [IsLocalization.Away (MvPolynomial.C a : MvPolynomial (VIx Dw) Γ(TF.Y.X, U.1)) A] :
    ∃ z : Sp A ⟶ Y₀ TF.X Z, ⊤ ≤ z ⁻¹ᵁ U₀ TF.X Z ∧ (∃ hU : ⊤ ≤ (z ≫ toBase TF Z) ⁻¹ᵁ U.1, ∀ r,
      ev (z ≫ toBase TF Z) U.1 hU r = algebraMap (MvPolynomial (VIx Dw) Γ(TF.Y.X, U.1)) A (MvPolynomial.C r)) ∧
      ((z ⁻¹ᵁ W : TopologicalSpace.Opens _) : Set (Sp A)).Nonempty ∧
      ∀ (S : Type) [CommRing S] (ψ : A →+* S) (hW : ⊤ ≤ (spMap ψ ≫ z) ⁻¹ᵁ W) (σ : E →+* ℂ),
        ∃ b : Matrix (Fin (Dw.mult σ)) (Fin (Dw.mult σ)) S, (∀ i j, i < j → b i j = 0) ∧
          ∀ i j, ψ (algebraMap (MvPolynomial (VIx Dw) Γ(TF.Y.X, U.1)) A
            (if h : i < j then MvPolynomial.X ⟨σ, ⟨(i, j), h⟩⟩ else if i = j then 1 else 0)) =
              ∑ m, b i m * ev (spMap ψ ≫ z) W hW ((L σ * N σ) m j) := by sorry
