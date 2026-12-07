-- Prove2me | Theorems.hex_d8.hex_e4.Thm_P2M_GlobalTheory_HeisTaylor_heisO_sub__a8c6f5d342d2
-- name    : P2M_GlobalTheory_HeisTaylor_heisO_sub__a8c6f5d342d2
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T21:06:36.066011+00:00
-- url     : https://prove2.me/theorems/d8e4c95c-eb36-566d-b421-dc3d59c07793
-- title:
--   P2 M Global Theory Heis Taylor heis O sub  a8c6f5d342d2: P2 M Global Theory Heis Taylor heis O sub  a8c6f5d342d2
-- statement:
--   The P2 M Global Theory Heis Taylor heis O sub  a8c6f5d342d2 construction uses the P2 M Global Theory Heis Taylor heis O sub  a8c6f5d342d2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HeisenbergTranslateThetaContinuousDifferentiable.lean#L55-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HeisenbergTranslateThetaContinuousDifferentiable.lean#L55-L56

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_fc.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealSizeNonneg
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Definitions.hex_7d.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaMatrixCoeffRapidDecayRealFunctional
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
import Definitions.hex_5a.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralNormSqEqToL2
import Definitions.hex_2e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CocompactTensor
import Definitions.hex_1c.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergTranslateThetaContinuousDifferentiable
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
open scoped ComplexOrder ENNReal NNReal ContDiff Topology
noncomputable section
open GlobalTheory GlobalTheory.HeisTaylor
open GlobalTheory.OrientedHeis GlobalTheory.Size
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {S T : HSp D}

theorem P2M_GlobalTheory_HeisTaylor_heisO_sub__a8c6f5d342d2 (u : WO S T) (φ φ' : WO S T → ℂ) : heisO ψ S T u (φ - φ') = heisO ψ S T u φ - heisO ψ S T u φ' := by sorry

alias «GlobalTheory».«HeisTaylor».«heisO_sub'» := P2M_GlobalTheory_HeisTaylor_heisO_sub__a8c6f5d342d2
