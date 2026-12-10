-- Prove2me | Theorems.hex_5c.hex_f1.Thm_GlobalTheory_FinPl_Inhab_inhabitants
-- name    : GlobalTheory.FinPl.Inhab.inhabitants
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T03:24:08.054092+00:00
-- url     : https://prove2.me/theorems/5cf18a7e-3d4d-55ed-9663-63bef54d6a5f
-- title:
--   Inhab: inhabitants
-- statement:
--   The Inhab construction uses the inhabitants property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PZeroHyperbolicZeroEqOne.lean#L513-L540
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PZeroHyperbolicZeroEqOne.lean#L513-L540

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_6f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CmHostImaginaryGeneratorNeZero
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Definitions.hex_eb.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HyperbolicZeroEmbeddingId
import Definitions.hex_d4.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBaseChangeFiniteAdeleRingEquiv
import Definitions.hex_66.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsGLEmbeddingUnitaryAdelicSplitPlaceBasis
import Definitions.hex_4c.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsAdelicTraceCharacterSplitSectionNeOne
import Definitions.hex_64.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSelfDualLatticeWithPrescribedSplitComponen
import Definitions.hex_f2.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemHomLatticeCompletionIffSupportedMaps
import Definitions.hex_af.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousSingleAt
import Definitions.hex_9d.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TwoLtCardResidueField
import Definitions.hex_ab.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InfinitelyManySplitPlaces
import Definitions.hex_6b.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EventuallyIncAMulMemIntAt
import Definitions.hex_01.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatticeLocalEqIntegralAlmostAll
import Definitions.hex_8d.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsNatEqMul
import Definitions.hex_75.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EventuallyExtUnramTwoNotMem
import Definitions.hex_20.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StandardCharacterConductorAlmostAll
import Definitions.hex_9a.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsUnifUnit
import Definitions.hex_9b.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsTameRamified
import Definitions.hex_c1.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSBExtFunEqHalfInd
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_0b.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PZeroHyperbolicZeroEqOne
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_ce.hex_50.Thm_GlobalTheory_SnMass_Inhab_inhabitants
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil ValuativeRel IsLocalRing Filter
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.Inhab
variable {D : D7}
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

theorem GlobalTheory.FinPl.Inhab.inhabitants (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (hψ : IsStdChar D ψ (-1)) :
    (∃ (v : Pl D) (p : SplitPt D (Fv D.host.F v)) (χ : AddChar (Fv D.host.F v) Circle) (B : BesLev D 1)
      (q : Unif (Fv D.host.F v)) (β : Frame p B.A (Fin 1)) (β₀ : Frame p B.V₀ (Fin 1 ⊕ Fin 1)) (L₀ : Lat B.V₀)
      (φ : Form (Fv D.host.F v) (Fin 1) (GA D B.A → ℂ)) (P : Pair (Fv D.host.F v) (Fin 1)),
      p.v = v ∧ 2 < Nat.card 𝓀[Fv D.host.F v] ∧ p.IsChar ψ χ ∧ χ ≠ 1 ∧ 0 < B.A.rank ∧ IsSelfDualC B.V₀ L₀ ∧
      GluedCore B L₀ q β β₀ P ∧ IsRam β φ ∧ φ P ≠ 0 ∧
      ∃ (LS : Lat B.V₀) (LT : Lat B.A) (f₀ : WO B.V₀ B.A → ℂ) (Ψ : Matrix (Fin 1) (Fin 1 ⊕ Fin 1) (Fv D.host.F v) → ℂ)
        (f : WO B.V₀ B.A → ℂ), f₀ ≠ 0 ∧ f ≠ 0 ∧ Over ψ β₀ β LS LT f₀ Ψ f) ∧
    (∃ (B : BesLev D 1) (J : JacLev D 1) (B' : BesLev D 0) (L₀ : Lat B.V) (M₀ : Lat B.V₀) (L₁ : Lat J.W) (M₁ : Lat J.W₀)
      (L₂ : Lat B'.V) (M₂ : Lat B'.V₀) (v : Pl D), 0 < B.A.rank ∧ 0 < J.W₀.rank ∧ 0 < B'.A.rank ∧
      GoodBF ψ B J L₀ M₀ L₁ M₁ v ∧ AdaptFB ψ J B' L₁ M₁ L₂ M₂ v ∧ SplitCore B M₀ v ∧ SplitCore B' M₂ v) ∧
    ∃ (B : BesLev D 0) (J : JacLev D 0) (s : StepBF ψ B J) (𝔉 : (WO B.V J.W → ℂ) → (WO B.V₀ J.W₀ → ℂ)),
      0 < B.A.rank ∧ 0 < J.W₀.rank ∧ (∀ P, IsFlatBF s P 𝔉) ∧ ∃ f, IsThetaFunO ψ B.V J.W f ∧ 𝔉 f ≠ 0 := by sorry
