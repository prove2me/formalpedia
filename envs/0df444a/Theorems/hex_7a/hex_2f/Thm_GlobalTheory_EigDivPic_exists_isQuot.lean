-- Prove2me | Theorems.hex_7a.hex_2f.Thm_GlobalTheory_EigDivPic_exists_isQuot
-- name    : GlobalTheory.EigDivPic.exists_isQuot
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:17:04.752898+00:00
-- url     : https://prove2.me/theorems/7a2fbae6-3139-5ce0-b1d6-6bd5f52839a6
-- title:
--   Eig Div Pic: exists is Quot
-- statement:
--   The Eig Div Pic construction uses the exists is Quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagSpacePullbackEigenDeterminantDivisorEqGraded.lean#L219-L291
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagSpacePullbackEigenDeterminantDivisorEqGraded.lean#L219-L291

import Mathlib
import Definitions.hex_c5.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GapGeSubKapBase
import Definitions.hex_95.hex_43.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FlagComponentFramedPointFrame
import Definitions.hex_59.hex_01.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DualGramInterpGram
import Definitions.hex_fa.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineStableLieEigenspaceFrame
import Definitions.hex_51.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEigenFrameChartVectorsCompactFlagSpaceAffi
import Definitions.hex_8f.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagDeterminantIso
import Definitions.hex_1a.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagSpacePullbackEigenDeterminantDivisorEqGraded
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_11.hex_a9.Thm_GlobalTheory_Ex_OneGen_ThG_move
import Theorems.hex_d2.hex_19.Thm_GlobalTheory_IsoDesc_exists_isQuot
import Theorems.hex_1e.hex_c5.Thm_GlobalTheory_LevelUnique_move
import Theorems.hex_86.hex_64.Thm_GlobalTheory_SS_FrobLB_Fix_gm
import Theorems.hex_65.hex_36.Thm_GlobalTheory_SecRingIso_exists_isQuot
import Theorems.hex_f6.hex_b8.Thm_GlobalTheory_ShFam_Descent_Chart_move
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_c5.hex_4e.Thm_GlobalTheory_ZH_TwSec_Fam_move
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CompHS GlobalTheory.CovTop GlobalTheory.HSApp GlobalTheory.Cartier
open GlobalTheory.AllWt (Psi wtOf cuspOn cuspW secZ ptF LiesOn)
open GlobalTheory.FlagMod (FlagCover)
open GlobalTheory.CompHt (hodgeWt)
open GlobalTheory.LevDesc (TypeFrame grpHR grpGHR levDet secRing move)
open GlobalTheory.IndefiniteRowSideFullHecke.LevelStructureAutomorphisms (LevelAut)
open GlobalTheory.OrbitSep
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EigDivPic
open GlobalTheory.FlagMod GlobalTheory.ShFam
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open MonoidalCategory CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
variable (TF : TorFlag Xo c) (Z : Comp Xo c) [IsIntegral (X₀ TF.Y Z)] {φ₀ : c.F →+* (X₀ TF.Y Z).functionField}
  (f₀ : EigFrame TF.Y φ₀ ((X₀ TF.Y Z).fromSpecStalk (genericPoint (X₀ TF.Y Z)) ≫ (barComp TF.Y Z).ι))
  (a : (E →+* ℂ) → ℤ)

theorem GlobalTheory.EigDivPic.exists_isQuot (D : CartierDiv (X₀ TF.Y Z))
    (h₀ : (X₀ TF.Y Z).fromSpecStalk (genericPoint (X₀ TF.Y Z)) ≫ s₀ TF.Y Z = spMap φ₀)
    (hD : ∀ (x : X₀ TF.Y Z) (φ : c.F →+* (X₀ TF.Y Z).presheaf.stalk x)
      (f : EigFrame TF.Y φ ((X₀ TF.Y Z).fromSpecStalk x ≫ (barComp TF.Y Z).ι))
      (fK : EigFrame TF.Y φ₀ ((X₀ TF.Y Z).fromSpecStalk (genericPoint (X₀ TF.Y Z)) ≫ (barComp TF.Y Z).ι)),
      (X₀ TF.Y Z).fromSpecStalk x ≫ s₀ TF.Y Z = spMap φ → f.IsMap (algebraMap _ (X₀ TF.Y Z).functionField) fK →
      D.IsEqn x (detPow a fK f₀))
    (k : TF.X.F.J) (O : (X₀ TF.Y Z).Opens) (g : (X₀ TF.Y Z).functionFieldˣ) (hg : ∀ x ∈ O, D.IsEqn x g)
    (O' : (Y₀ TF.X Z).Opens) (hk : O' ≤ inc₀ TF.X Z ⁻¹ᵁ TF.X.F.U k) (hO : O' ≤ π₀ TF.X Z ⁻¹ᵁ O) (y : Y₀ TF.X Z)
    (hy : y ∈ O') : ∃ W : (Y₀ TF.X Z).Opens, W ≤ O' ∧ y ∈ W ∧ ∃ s : Γ(Y₀ TF.X Z, W)ˣ,
      ∀ y' ∈ W, IsQuot TF Z f₀ a k g y' (gm (𝟙 _) y' W s) := by sorry
