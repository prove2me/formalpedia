-- Prove2me | Theorems.hex_77.hex_33.Thm_GlobalTheory_Unf_enorm_fl_le
-- name    : GlobalTheory.Unf.enorm_fl_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:19:57.166609+00:00
-- url     : https://prove2.me/theorems/77333f5a-d530-5bba-b7df-c16680fc5583
-- title:
--   Unf: enorm fl le
-- statement:
--   The Unf construction uses the enorm fl le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/BesselPeriodThetaLiftEqIntegralKernel.lean#L24-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/BesselPeriodThetaLiftEqIntegralKernel.lean#L24-L35

import Mathlib
import Definitions.hex_97.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_KerBF
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_1d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocallyCompactSecondCountableT2
import Definitions.hex_43.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FubiniCompactQuotient
import Definitions.hex_ee.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnfoldingBasePointFourierJacobiGroupStatement
import Definitions.hex_e9.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ConjBesselCharacterIsUnfoldingThetaFunctionOfGraStatement
import Definitions.hex_25.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagUnipotentUnfoldingBesselFourierJacobiEqStatement
import Definitions.hex_64.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnfoldedBesselJacobiKernelLawsStatement
import Definitions.hex_20.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousFlatMapWeilRepresentationJointStatement
import Definitions.hex_08.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnfoldedBesselJacobiIntegralAbsLeStatement
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnfoldOverFlagUnipotentThetaLiftStatement
import Definitions.hex_31.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RationalUnitarySubgroupCountableDiscreteFundDomaStatement
import Definitions.hex_e8.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselPeriodThetaLiftEqIntegralKernel
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
open GlobalTheory GlobalTheory.Unf

theorem GlobalTheory.Unf.enorm_fl_le {D : D7} (ψ : AddChar (AF D.host.F) ℂ) {V V₀ : HSp D} {ρ : ℕ} (d : HypDec V V₀ ρ) (W : HSp D)
    (v : VolM D W.rank ρ) (vb : VolM D ρ V₀.rank) (vU : VolU D ρ) (Th : GA D V → ℂ) (hTh : ∀ n, ‖Th n‖ ≤ 1)
    (x : Mx D W.rank ρ) (Ψ : WO V W → ℂ) :
    ‖fl ψ d W v vb vU Th x Ψ‖ₑ ≤
      ∫⁻ u, ∫⁻ b in vb.𝓕, ‖d.mixS W ψ v.μ v.𝓕 Ψ (x ⬝ u.1.1) (x ⬝ b)‖ₑ ∂vb.μ ∂vU.ν := by sorry
