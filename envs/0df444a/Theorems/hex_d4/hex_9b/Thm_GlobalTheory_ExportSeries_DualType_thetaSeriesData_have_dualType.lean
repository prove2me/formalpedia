-- Prove2me | Theorems.hex_d4.hex_9b.Thm_GlobalTheory_ExportSeries_DualType_thetaSeriesData_have_dualType
-- name    : GlobalTheory.ExportSeries.DualType.thetaSeriesData_have_dualType
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:43:20.101207+00:00
-- url     : https://prove2.me/theorems/d49b32a5-4c6e-5fbf-8920-564a49136beb
-- title:
--   Dual Type: theta Series Data have dual Type
-- statement:
--   The Dual Type construction uses the theta Series Data have dual Type property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DualTypePlacesIsSplitNonconjugateOfAdmissible.lean#L581-L596
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DualTypePlacesIsSplitNonconjugateOfAdmissible.lean#L581-L596

import Mathlib
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleEmptyOfGood
import Definitions.hex_14.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StepVectorLiftPairFlagLevelRealizedChain
import Definitions.hex_7b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdjointHalfDatumStabilizerPairMove
import Definitions.hex_c7.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FrameMatrixMovedHomIntegralReductions
import Definitions.hex_eb.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmPureTensorOOfFinite
import Definitions.hex_84.hex_63.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_PureTensorLIntertwine
import Definitions.hex_ae.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetTwoDiagBlocksPropertiesStatement
import Definitions.hex_e0.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameTwistFamilySpecializationGoodStatement
import Definitions.hex_f0.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VacC
import Definitions.hex_45.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualTypeResidueCharsUnramifiedTupleStatement
import Definitions.hex_67.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionTrivialOffSupport
import Definitions.hex_99.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryDetCharacterEqProdResidueGoodBaseFrameStatement
import Definitions.hex_74.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualTypePlacesIsSplitNonconjugateOfAdmissible
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum
  IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Links (PolF)
open Formalism.L2.NTheta (IsIdemAt)
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.ExportSeries GlobalTheory.ExportSeries.DualType
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.StepLaw (ResAt UnrOff)
variable {D : D7} {S T : HSp D}
variable {B : Base S T}
open Classical

theorem GlobalTheory.ExportSeries.DualType.thetaSeriesData_have_dualType (hB : B.Good) (hS : S.SigOK) {ψ : Twist D Circle} (hψ : ψ.Good) (hQ : B.admitted ψ.Q) :
    (∀ ω : PairRep S T, B.IsWeil ψ.chi ω → ∀ k ∈ GfC S, ∀ hJ : finPt S k ∈ B.levJ ψ,
      ω (k, 1) (B.vecFlat ψ) = ((B.levLam ψ ⟨_, hJ⟩ : ℂˣ) : ℂ)⁻¹ • B.vecFlat ψ ∧
        ∀ P : PolF D T.rank S.rank, ω (k, 1) (B.F.fock (B.vecFlat ψ) P) = ((B.levLam ψ ⟨_, hJ⟩ : ℂˣ) : ℂ)⁻¹ • B.F.fock (B.vecFlat ψ) P) ∧
    (∀ ω : PairRep S T, B.IsWeil 1 ω → ∀ κ ∈ GfC T, Lev.finE T κ ∈ St B.F.βT →
      (∀ PP ∈ B.G.Pg, redFn B.F.βT PP (Lev.finE T κ) = 1) →
      ∀ (h : GA D S) (P : PolF D T.rank S.rank) (g : GA D T), B.gen ω ψ h P (g * κ) = B.gen ω ψ h P g) ∧
    (∀ (C : Type) [AddCommGroup C] [Fintype C] (u : UnivTwist D C) (Q : Finset (Pl D.host.E)), u.Good Q → B.admitted Q →
      ∀ Φ : ∀ PP : Pl D.host.E, C → Matrix (Fin T.rank) (Fin S.rank) (kP PP) → ℚ, Base.IsAdmFam u Q Φ →
      ∀ ω : PairRep S T, B.IsWeil 1 ω → ∀ κ ∈ GfC T, Lev.finE T κ ∈ St B.F.βT →
      (∀ PP ∈ B.G.Pg, redFn B.F.βT PP (Lev.finE T κ) = 1) →
      ∀ (h : GA D S) (P : PolF D T.rank S.rank) (a : ↥Q → C) (g : GA D T),
        B.xiCoef ω u Q Φ h P a (g * κ) = B.xiCoef ω u Q Φ h P a g) := by sorry
