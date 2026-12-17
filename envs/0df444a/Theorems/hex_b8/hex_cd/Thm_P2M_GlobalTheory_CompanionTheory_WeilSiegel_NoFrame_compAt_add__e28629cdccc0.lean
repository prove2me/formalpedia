-- Prove2me | Theorems.hex_b8.hex_cd.Thm_P2M_GlobalTheory_CompanionTheory_WeilSiegel_NoFrame_compAt_add__e28629cdccc0
-- name    : P2M_GlobalTheory_CompanionTheory_WeilSiegel_NoFrame_compAt_add__e28629cdccc0
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:04:21.74548+00:00
-- url     : https://prove2.me/theorems/b8cd709c-b640-51ab-a7d9-098f7e6ffd50
-- title:
--   P2 M Global Theory Companion Theory Weil Siegel No Frame comp At add  e28629cdccc0: P2 M Global Theory Companion Theory Weil Siegel No Frame comp At add  e28629cdccc0
-- statement:
--   The P2 M Global Theory Companion Theory Weil Siegel No Frame comp At add  e28629cdccc0 construction uses the P2 M Global Theory Companion Theory Weil Siegel No Frame comp At add  e28629cdccc0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FrameIntegralEqCoefficientNonrepresented.lean#L112-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FrameIntegralEqCoefficientNonrepresented.lean#L112-L114

import Mathlib
import Definitions.hex_72.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsBlockNFZeroOne
import Definitions.hex_42.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableOfMulUnimodular
import Definitions.hex_04.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsWeilFormulas
import Definitions.hex_b3.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSeriesFactorizableRestrictionFinite
import Definitions.hex_ec.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MoveRationalInvariant
import Definitions.hex_1c.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergTranslateThetaContinuousDifferentiable
import Definitions.hex_b4.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsNonnegativeSchwartzBumpStatement
import Definitions.hex_82.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TamagawaFourierIntegrableStatement
import Definitions.hex_6a.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianCoordinatesTracePairingStatement
import Definitions.hex_e3.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PositiveOnSubspaceOpenStatement
import Definitions.hex_44.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PositivityPullsBackToSubspaceStatement
import Definitions.hex_17.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GramMapContinuousHermitianStatement
import Definitions.hex_df.hex_32.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianScalarSequenceTendsZeroStatement
import Definitions.hex_16.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NonrepresentedSignatureObstructionStatement
import Definitions.hex_14.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OfHermEBijective
import Definitions.hex_bc.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrameIntegralEqCoefficientNonrepresented
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.NoFrame
variable {D : D7}

theorem P2M_GlobalTheory_CompanionTheory_WeilSiegel_NoFrame_compAt_add__e28629cdccc0 (θ : InfFam D) (ρ : D.what₂.Tau) {m n : ℕ} (a b : Mx D m n) :
    compAt θ ρ (a + b) = compAt θ ρ a + compAt θ ρ b := by sorry

alias «GlobalTheory».«CompanionTheory».«WeilSiegel».«NoFrame».«compAt_add'» := P2M_GlobalTheory_CompanionTheory_WeilSiegel_NoFrame_compAt_add__e28629cdccc0
