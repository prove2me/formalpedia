-- Prove2me | Theorems.hex_a9.hex_c5.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__WeilU_cell_inj_7bf159538c3c
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__WeilU_cell_inj_7bf159538c3c
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T09:42:41.999281+00:00
-- url     : https://prove2.me/theorems/a9c5880f-3678-5f57-bbe8-1afda75c22f2
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Weil U cell inj 7bf159538c3c: P2 M Global Theory Companion Theory Hypotheses  Weil U cell inj 7bf159538c3c
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Weil U cell inj 7bf159538c3c construction uses the P2 M Global Theory Companion Theory Hypotheses  Weil U cell inj 7bf159538c3c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SummableCell.lean#L82-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SummableCell.lean#L82-L91

import Mathlib
import Definitions.hex_92.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ValueFormula
import Definitions.hex_16.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__AdelicConjTransposeBlockMatrixTwoByTwoFin_a0f6f0cb8c23f92f
import Definitions.hex_3d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HypsSatisfiable
import Definitions.hex_ec.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasDerivAtAndIsTheta
import Definitions.hex_f9.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSiegelParabolicConjDoubledCompact
import Definitions.hex_aa.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsStandardUnitaryChartDoubledSpace
import Definitions.hex_80.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StandardUnitaryChartMemRationalIff
import Definitions.hex_55.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemDoublingSiegelParabolicIffChartMemSiegelUnn
import Definitions.hex_fb.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsWeilDatumTransportSchwartzBruhatStandard
import Definitions.hex_c4.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TransportedSchrodingerStandardLeviAction
import Definitions.hex_92.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TransportedSchrodingerSiegelUnipotentAction
import Definitions.hex_dd.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeylFormulaStandardUnitaryGroupWeilDatum
import Definitions.hex_3c.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ShiftedAdditiveCharacterArchimedeanParameters
import Definitions.hex_9b.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsHeckeCharRestrictionEtaInv
import Definitions.hex_5f.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaKernelEqTsumSchrodingerFunction
import Definitions.hex_8e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CosetSumAlongMulEquivSubgroups
import Definitions.hex_06.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubledFlatSectionEqTranslateStandardSection
import Definitions.hex_c3.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchrodingerThetaEqSchwartzBruhat
import Definitions.hex_ce.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelParabolicUnnMatrixBlockUpperTriangular
import Definitions.hex_c7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDecompositionUnitary
import Definitions.hex_6b.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousLeviBlock
import Definitions.hex_04.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelEisensteinConvergent
import Definitions.hex_ff.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilSchwartzParabolicEquivariant
import Definitions.hex_46.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaSectionContinuous
import Definitions.hex_8e.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSymmUnitaryChart
import Definitions.hex_ca.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SummableCell
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct ENNReal Matrix Classical
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.Eis GlobalTheory GlobalTheory.SiegelFormula
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.AdelicU GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.Core.Rk.SWLaw GlobalTheory.Core.Rk.SW GlobalTheory.StdUnn
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.WeilU
open GlobalTheory.StdUnn.Model GlobalTheory.StdUnn.LeftInvSect
variable {D : D7}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__WeilU_cell_inj_7bf159538c3c {n : ℕ} {w u u' : G D n} (hw : mat w = blk4 0 1 (-1) 0) {b b' : Mx D n n} (hu : mat u = blk4 1 b 0 1)
    (hu' : mat u' = blk4 1 b' 0 1) (h : (w * u') * (w * u)⁻¹ ∈ P D n) : b = b' := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«WeilU».«cell_inj» := P2M_GlobalTheory_CompanionTheory_Hypotheses__WeilU_cell_inj_7bf159538c3c
