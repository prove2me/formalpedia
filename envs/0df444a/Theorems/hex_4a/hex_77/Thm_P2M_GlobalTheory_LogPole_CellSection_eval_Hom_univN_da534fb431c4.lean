-- Prove2me | Theorems.hex_4a.hex_77.Thm_P2M_GlobalTheory_LogPole_CellSection_eval_Hom_univN_da534fb431c4
-- name    : P2M_GlobalTheory_LogPole_CellSection_eval_Hom_univN_da534fb431c4
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:22:52.34823+00:00
-- url     : https://prove2.me/theorems/4a77dcef-b16e-57c8-ae8d-cf8f7ebe5234
-- title:
--   P2 M Global Theory Log Pole Cell Section eval Hom univ N da534fb431c4: P2 M Global Theory Log Pole Cell Section eval Hom univ N da534fb431c4
-- statement:
--   The P2 M Global Theory Log Pole Cell Section eval Hom univ N da534fb431c4 construction uses the P2 M Global Theory Log Pole Cell Section eval Hom univ N da534fb431c4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBigCellSectionOverBasicOpenInterior.lean#L295-L303
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBigCellSectionOverBasicOpenInterior.lean#L295-L303

import Mathlib
import Definitions.hex_09.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBaseFrame
import Definitions.hex_3f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_P22
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameVectorIsCombinationEigenbasisFlagSpacePoint
import Definitions.hex_64.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BigCellFramedPointVectorsLowerTriangularEigenbas
import Definitions.hex_bb.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BigCellEigenbasisCombinationCoeffUnique
import Definitions.hex_9d.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BigCellPointEqOfBaseAndCellCoordinatesEq
import Definitions.hex_22.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBigCellSectionOverBasicOpenInterior
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1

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

theorem P2M_GlobalTheory_LogPole_CellSection_eval_Hom_univN_da534fb431c4 {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B) (g : C →+* B)
    (N : ∀ σ : E →+* ℂ, Matrix (Fin (Dw.mult σ)) (Fin (Dw.mult σ)) C) (h0 : ∀ σ i j, j < i → N σ i j = 0)
    (h1 : ∀ σ i, N σ i i = 1) (σ : E →+* ℂ) (i j : Fin (Dw.mult σ)) :
    MvPolynomial.eval₂Hom f (fun a => g (cellCoord N a)) (univN Dw A σ i j) = g (N σ i j) := by sorry

alias «GlobalTheory».«LogPole».«CellSection».«eval₂Hom_univN» := P2M_GlobalTheory_LogPole_CellSection_eval_Hom_univN_da534fb431c4
