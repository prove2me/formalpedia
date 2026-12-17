-- Prove2me | Theorems.hex_73.hex_85.Thm_P2M_GlobalTheory_BigOn_Exp_SerBase_unitOff_inv_mul__d213a80711e9
-- name    : P2M_GlobalTheory_BigOn_Exp_SerBase_unitOff_inv_mul__d213a80711e9
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:08:48.563695+00:00
-- url     : https://prove2.me/theorems/738573fd-b458-52fe-b03d-bd82c9e1b753
-- title:
--   P2 M Global Theory Big On Exp Ser Base unit Off inv mul  d213a80711e9: P2 M Global Theory Big On Exp Ser Base unit Off inv mul  d213a80711e9
-- statement:
--   The P2 M Global Theory Big On Exp Ser Base unit Off inv mul  d213a80711e9 construction uses the P2 M Global Theory Big On Exp Ser Base unit Off inv mul  d213a80711e9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatDatumSeriesUnitTimesKernelSeries.lean#L24-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatDatumSeriesUnitTimesKernelSeries.lean#L24-L33

import Mathlib
import Definitions.hex_f4.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceOfAt
import Definitions.hex_e0.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatThetaQuotientAtPrincipalLevelProof
import Definitions.hex_76.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsCentAtScalar
import Definitions.hex_ea.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralUniformiserActsByDilationTameKernelStatement
import Definitions.hex_29.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameKernelVectorUnitMulDilatedFlatStatement
import Definitions.hex_0c.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompAtMtOfMemGfC
import Definitions.hex_eb.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmPureTensorOOfFinite
import Definitions.hex_8d.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsThetaFunOOfThetaAt
import Definitions.hex_eb.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatDatumSeriesUnitTimesKernelSeries
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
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
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
open Formalism.IndefR.FWT Formalism.IndefR.Datum GlobalTheory.BigTop GlobalTheory.OntoChain GlobalTheory.RealIndexBound GlobalTheory.OnTies GlobalTheory.SeriesTie GlobalTheory.OnCmp
open GlobalTheory.BigOn GlobalTheory.BigOn.Exp Formalism.L2.Theta GlobalTheory.ExportSeries GlobalTheory.ConjTwist GlobalTheory.FlatVecSum GlobalTheory.BaseCmp
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.BigOn GlobalTheory.BigOn.Exp GlobalTheory.BigOn.Exp.SerBase

theorem P2M_GlobalTheory_BigOn_Exp_SerBase_unitOff_inv_mul__d213a80711e9 {N : ℕ} {u v : ℂ} (hu : UnitOff N u) (hv : UnitOff N v) : UnitOff N (u * v)⁻¹ := by sorry

alias «GlobalTheory».«BigOn».«Exp».«SerBase».«unitOff_inv_mul'» := P2M_GlobalTheory_BigOn_Exp_SerBase_unitOff_inv_mul__d213a80711e9
