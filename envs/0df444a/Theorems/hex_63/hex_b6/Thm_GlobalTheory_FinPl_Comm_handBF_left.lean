-- Prove2me | Theorems.hex_63.hex_b6.Thm_GlobalTheory_FinPl_Comm_handBF_left
-- name    : GlobalTheory.FinPl.Comm.handBF_left
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T01:33:50.425896+00:00
-- url     : https://prove2.me/theorems/63b61b5c-57f1-508a-b705-b7d07c5bcef1
-- title:
--   Comm: hand BF left
-- statement:
--   The Comm construction uses the hand BF left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DoubleThetaUnfoldingEquivariantUnitaryGroups.lean#L52-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DoubleThetaUnfoldingEquivariantUnitaryGroups.lean#L52-L58

import Mathlib
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_e6.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegrationByPartsRightDerivativeAdelicQuotient
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_ca.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryUnimodularExistsFundamentalDomain
import Definitions.hex_35.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousIntegralCompactAutomorphicQuotientParaStatement
import Definitions.hex_13.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilRepresentationRationalTranslateSubstitutionStatement
import Definitions.hex_6c.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselToFourierJacobiHandedFamilyContinuousAutomStatement
import Definitions.hex_e0.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PairedThetaKernelContinuousAndRationallyInvarianStatement
import Definitions.hex_b6.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierJacobiHandOffAutomorphicStatement
import Definitions.hex_b2.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubleThetaUnfoldingEquivariantUnitaryGroups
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
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil ValuativeRel IsLocalRing
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.Comm
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ}
variable {ρ : ℕ} {B : BesLev D ρ} {J : JacLev D ρ} (s : StepBF ψ B J) {L' : HSp D} {ζ' : Fin L'.rank → D.host.E}
  (l : Link B L' ζ')

theorem GlobalTheory.FinPl.Comm.handBF_left {φ φ' : GA D B.A → ℂ} {Ξ : WO B.V₀ J.W₀ → ℂ} (hφ : IsContAut B.A φ) (hφ' : IsContAut B.A φ')
    (hΞ : IsThetaFunO ψ B.V₀ J.W₀ Ξ) (c : ℂ) :
    handBF s l (c • φ + φ') Ξ = star c • handBF s l φ Ξ + handBF s l φ' Ξ := by sorry
