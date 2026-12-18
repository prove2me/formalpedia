-- Prove2me | Theorems.hex_91.hex_17.Thm_GlobalTheory_CovHt_Link_SemiCont_exists_formula
-- name    : GlobalTheory.CovHt.Link.SemiCont.exists_formula
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-17T21:55:19.649621+00:00
-- url     : https://prove2.me/theorems/91177d42-5fd9-5ea8-8ee6-6427a790fee9
-- title:
--   Semi Cont: exists formula
-- statement:
--   The Semi Cont construction uses the exists formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicPointAffineApprox.lean#L254-L334
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicPointAffineApprox.lean#L254-L334

import Mathlib
import Definitions.hex_51.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DrAtNonneg
import Definitions.hex_45.hex_40.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GrNormPosOfBasis
import Definitions.hex_59.hex_01.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DualGramInterpGram
import Definitions.hex_23.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineEigenframeFlag
import Definitions.hex_20.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TangentBasisOfSplitTorsion
import Definitions.hex_da.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineStableTangentBasis
import Definitions.hex_9d.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PreModelChartValues
import Definitions.hex_3f.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicPointAffineApprox
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk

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
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Pad.Guard GlobalTheory.TrueGeo GlobalTheory.Cartier
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.FlagEmb (StabBasis Tn)
open GlobalTheory GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.CovHt.Link.SemiCont
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
variable {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
variable {Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c (algebraMap (𝓞 c.F) c.F)} {F : Type} [Field F] {e : F ≃+* c.F}
  (Y : FlagCpt Z e)

theorem GlobalTheory.CovHt.Link.SemiCont.exists_formula (n : Letter Dw → ℤ) (f : Y.Y.Fn) (hf : ∀ y, (divOf Y n).RegularAt y f) (ξ : Y.Y.X)
    (W₀ : Y.Y.X.Opens) (hξ : ξ ∈ W₀) :
    ∃ (W : Y.Y.X.Opens) (hW : IsAffineOpen W) (φ : c.F →+* Γ(Y.Y.X, W)) (xW : Sp Γ(Y.Y.X, W) ⟶ Z.X)
      (fW : EigFrame Z φ xW) (r : Γ(Y.Y.X, W)), ξ ∈ W ∧ W ≤ W₀ ∧ xW = hW.fromSpec ≫ Y.π ≫ genι Z ∧
      ∀ (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] (y : Y.Y.X) (ψ : Y.Y.X.presheaf.stalk y →+* C)
        (ε : Γ(Y.Y.X, W) →+* C), y ∈ W → spMap ψ ≫ stalkPt Y.Y y = spMap ε ≫ hW.fromSpec →
        ∀ (φ' : c.F →+* Y.Y.X.presheaf.stalk y) (g : EigFrame Z φ' (stalkPt Y.Y y ≫ Y.π ≫ genι Z))
          (t : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → Y.Y.Fnˣ),
          g.Tri (algebraMap (Y.Y.X.presheaf.stalk y) Y.Y.X.functionField) Y.f0 t →
        ∃ a : Y.Y.X.presheaf.stalk y, algebraMap _ Y.Y.X.functionField a =
            f * ((∏ z : Letter Dw, t z.1 z.2 ^ n z : Y.Y.Fnˣ) : Y.Y.Fn) ∧
          ‖ψ a‖ * Real.exp (∑ z : Letter Dw, (n z : ℝ) * Real.log (grNorm Z.t
            (spMap ψ ≫ stalkPt Y.Y y ≫ Y.π ≫ genι Z) (latDR Z.t (spMap ψ ≫ stalkPt Y.Y y ≫ Y.π ≫ genι Z))
            (fun i => spMap (dualMap ψ) ≫ g.v z.1 i) z.2)) =
        ‖ε r‖ * Real.exp (∑ z : Letter Dw, (n z : ℝ) * Real.log (grNorm Z.t (spMap ε ≫ xW)
          (latDR Z.t (spMap ε ≫ xW)) (fun i => spMap (dualMap ε) ≫ fW.v z.1 i) z.2)) := by sorry
