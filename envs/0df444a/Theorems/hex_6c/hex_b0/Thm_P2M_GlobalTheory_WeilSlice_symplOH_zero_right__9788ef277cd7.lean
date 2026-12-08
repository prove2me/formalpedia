-- Prove2me | Theorems.hex_6c.hex_b0.Thm_P2M_GlobalTheory_WeilSlice_symplOH_zero_right__9788ef277cd7
-- name    : P2M_GlobalTheory_WeilSlice_symplOH_zero_right__9788ef277cd7
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T02:33:52.498184+00:00
-- url     : https://prove2.me/theorems/6cb0eb0c-26c1-59bf-a89c-0f53abd730a3
-- title:
--   P2 M Global Theory Weil Slice sympl OH zero right  9788ef277cd7: P2 M Global Theory Weil Slice sympl OH zero right  9788ef277cd7
-- statement:
--   The P2 M Global Theory Weil Slice sympl OH zero right  9788ef277cd7 construction uses the P2 M Global Theory Weil Slice sympl OH zero right  9788ef277cd7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/WeilOperatorOneVariableKeepsThetaFunctions.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/WeilOperatorOneVariableKeepsThetaFunctions.lean#L23-L24

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_9e.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaOfHeisenbergIntertwinerBoundedAtZeroStatement
import Definitions.hex_e6.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaFunctionProductsSlicesOrthogonalDecompositiStatement
import Definitions.hex_f7.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilOperatorOrthSummandSlicesSobolevBoundedStatement
import Definitions.hex_cb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsInfFamFamily
import Definitions.hex_42.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilOperatorOneVariableKeepsThetaFunctions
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
open GlobalTheory GlobalTheory.WeilSlice
variable {D : D7}

theorem P2M_GlobalTheory_WeilSlice_symplOH_zero_right__9788ef277cd7 (S T : HSp D) (x : WO S T) : symplOH S T x 0 = 0 := by sorry

alias «GlobalTheory».«WeilSlice».«symplOH_zero_right'» := P2M_GlobalTheory_WeilSlice_symplOH_zero_right__9788ef277cd7
