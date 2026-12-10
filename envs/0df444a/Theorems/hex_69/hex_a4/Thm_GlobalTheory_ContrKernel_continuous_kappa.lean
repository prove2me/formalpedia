-- Prove2me | Theorems.hex_69.hex_a4.Thm_GlobalTheory_ContrKernel_continuous_kappa
-- name    : GlobalTheory.ContrKernel.continuous_kappa
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T05:51:23.245202+00:00
-- url     : https://prove2.me/theorems/69a480c1-a9d5-5ed6-8894-5b6ebb4c2fe9
-- title:
--   Contr Kernel: continuous kappa
-- statement:
--   The Contr Kernel construction uses the continuous kappa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/WeilDatumProductCompatibility.lean#L32-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/WeilDatumProductCompatibility.lean#L32-L34

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_8f.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaTensorRuleOrthogonalSumSourceStatement
import Definitions.hex_c7.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaTensorRuleTargetOrthogonalSumStatement
import Definitions.hex_e9.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilOperatorCommutesSuperpositionSlicesSourceStatement
import Definitions.hex_c5.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilRepCommutesSliceSuperpositionTargetStatement
import Definitions.hex_4d.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilRepConjSourceLineEqTargetLineStatement
import Definitions.hex_da.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilDatumPreservesThetaFundamentalDomainPairingStatement
import Definitions.hex_50.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselLineLinkGramSimilitudeBijectiveStatement
import Definitions.hex_80.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousIsotropicSandwichMeanTranslation
import Definitions.hex_b3.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilDatumProductCompatibility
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
noncomputable section
open GlobalTheory GlobalTheory.ContrKernel
variable {D : D7}

theorem GlobalTheory.ContrKernel.continuous_kappa {ρ : ℕ} {B : BesLev D ρ} {L' : HSp D} {ζ' : Fin L'.rank → D.host.E} (l : Link B L' ζ')
    (S : HSp D) : Continuous (l.κ S) := by sorry
