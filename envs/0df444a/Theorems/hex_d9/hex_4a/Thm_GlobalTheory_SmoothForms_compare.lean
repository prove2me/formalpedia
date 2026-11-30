-- Prove2me | Theorems.hex_d9.hex_4a.Thm_GlobalTheory_SmoothForms_compare
-- name    : GlobalTheory.SmoothForms.compare
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:38:56.864497+00:00
-- url     : https://prove2.me/theorems/d94a560d-c8f0-518c-8ca4-025216f7859f
-- title:
--   Smooth Forms: compare
-- statement:
--   The Smooth Forms construction uses the compare property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsSigmaList.lean#L544-L580
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsSigmaList.lean#L544-L580

import Mathlib
import Definitions.hex_6d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_DenomBound
import Definitions.hex_0a.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PolarConjTranspose
import Definitions.hex_cb.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HasSmoothLogNearOneOfIsUnitaryLieExpDataStatement
import Definitions.hex_b6.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SmoothInExponentialCoordsIffFirstSecondKindStatement
import Definitions.hex_61.hex_86.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CommutingAlgebrasFiniteSpanStatement
import Definitions.hex_d8.hex_23.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryLieGeneratorsRepStatement
import Definitions.hex_fb.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsEnvelopingAlgHomUnitaryLieAlgebraStatement
import Definitions.hex_50.hex_be.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EnvelopingMapSurjectiveStatement
import Definitions.hex_09.hex_73.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlacesStatement
import Definitions.hex_09.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryAdelicHeightCosetLeNormInfPowStatement
import Definitions.hex_2b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NormInfSubmultiplicativeLeAdelicHeightStatement
import Definitions.hex_81.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryLatticeDenominatorHeightBoundProofStatement
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsFiniteCosetsAdelicUnitaryBoundedDenominatoStatement
import Definitions.hex_9f.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryReductionPolynomialHeightBoundStatement
import Definitions.hex_40.hex_13.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_OrthogonalAnisotropicFrameBoundedCMStatement
import Definitions.hex_fd.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ShortLatticeVectorBoundedSizeOfOrthogonalFrameStatement
import Definitions.hex_ab.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AnisotropicFiniteLengthsOfShortLatticeVectorStatement
import Definitions.hex_9a.hex_86.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_OrthogonalFrameOfAnisotropicFiniteLengthsStatement
import Definitions.hex_20.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsSigmaList
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies Matrix
open scoped TensorProduct ContDiff
open GlobalTheory GlobalTheory.SmoothForms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance 100] LieRing.ofAssociativeRing
variable {D : D7}
variable (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ))
variable {θ} {V : HSp D}
variable {X : ThetaX D}

theorem GlobalTheory.SmoothForms.compare (D : D7) :
    (∀ θ, IsInfFam (D := D) θ → ∀ V : HSp D, (∃! e, IsExpFam θ V e) ∧ ∀ e, IsExpFam θ V e →
      (∀ τ, lieAt V τ = lieU (gramAt D V τ)) ∧
      (∀ τ (Y : LieAt V τ) t, oneP θ V τ Y.1 t = e (t • atPlace V τ Y)) ∧
      (∀ τ (Y : LieAt V τ) φ, Rder θ V τ Y.1 φ = lieDer V e (atPlace V τ Y) φ) ∧
      (∀ τ, ∃ c : ℕ → List (LieAt V τ) →₀ ℂ,
        Subalgebra.center ℂ (EnvAt V τ) = Algebra.adjoin ℂ (Set.range fun k => envOf V τ (c k)) ∧
        ∀ k φ, IsSmoothInf V e φ → gelf θ V τ k φ = envDer V e τ (c k) φ) ∧
      (∀ φ : GA D V → ℂ, (∀ (k : ℕ) (τs : Fin k → D.what₂.Tau) (Xs : Fin k → Matrix (Fin V.rank) (Fin V.rank) ℂ),
        (∀ i, Xs i ∈ lieAt V (τs i)) → ∀ g,
          ContDiff ℝ ∞ fun t : Fin k → ℝ => φ (g * (List.ofFn fun i => oneP θ V (τs i) (Xs i) (t i)).prod)) ↔
        IsSmoothInf V e φ) ∧
      (∀ φ, IsSmoothInf V e φ →
        ((∃ W : Submodule ℂ (GA D V → ℂ), FiniteDimensional ℂ W ∧ φ ∈ W ∧ ∀ τ k, ∀ f ∈ W, gelf θ V τ k f ∈ W) ↔
          ∀ τ, IsZFiniteAt V e τ φ)) ∧
      (∀ φ, IsAutFun V φ → IsSmoothInf V e φ →
        ((∃ N : ℕ, ∀ l : List (D.what₂.Tau × Matrix (Fin V.rank) (Fin V.rank) ℂ), (∀ p ∈ l, p.2 ∈ lieAt V p.1) →
          ∀ x, ∃ C : ℝ, ∀ g ∈ GinfC V,
            ‖(l.foldr (fun p f => Rder θ V p.1 p.2 f) φ) (x * g)‖ ≤ C * normInf θ V g ^ N) ↔
          IsUnifModerate θ V e φ))) ∧
    (∀ θ, IsInfFam (D := D) θ → ∀ (V : HSp D) φ, IsAutFunSm θ V φ ↔ IsSmoothAutForm V φ) ∧
    ∀ (X : ThetaX D) (T : ThetaTied D X),
      (ThetaSmoothnessCondition T ↔ ∀ V : HSp D, V.SigOK → ∀ φ : GA D V → ℂ, (∃ F : X.AF V, T.ev V F = φ) ↔ IsSmoothAutForm V φ) ∧
      (FormsTied T ↔ ThetaSmoothnessCondition T ∧
        ∀ V : HSp D, ¬ V.SigOK → ∀ φ : GA D V → ℂ, (∃ F : X.AF V, T.ev V F = φ) ↔ IsSmoothAutForm V φ) := by sorry
