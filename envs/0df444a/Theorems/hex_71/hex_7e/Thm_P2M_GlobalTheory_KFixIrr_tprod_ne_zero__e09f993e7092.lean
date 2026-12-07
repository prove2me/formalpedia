-- Prove2me | Theorems.hex_71.hex_7e.Thm_P2M_GlobalTheory_KFixIrr_tprod_ne_zero__e09f993e7092
-- name    : P2M_GlobalTheory_KFixIrr_tprod_ne_zero__e09f993e7092
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:14:12.371956+00:00
-- url     : https://prove2.me/theorems/717e0c70-03be-5363-9eeb-962a12bb3ea5
-- title:
--   P2 M Global Theory KFix Irr tprod ne zero  e09f993e7092: P2 M Global Theory KFix Irr tprod ne zero  e09f993e7092
-- statement:
--   The P2 M Global Theory KFix Irr tprod ne zero  e09f993e7092 construction uses the P2 M Global Theory KFix Irr tprod ne zero  e09f993e7092 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KFixedIrreducibleLowestDegree.lean#L39-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KFixedIrreducibleLowestDegree.lean#L39-L45

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_59.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KStab
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_99.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KEqOnId
import Definitions.hex_f3.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixPartEqBotOfLt
import Definitions.hex_8f.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemDegLE
import Definitions.hex_10.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemTensSpan
import Definitions.hex_c2.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorIrreducibleModules
import Definitions.hex_c0.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterComponentDegreeLowerBoundStatement
import Definitions.hex_15.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestDegreeComponentNonzeroStatement
import Definitions.hex_67.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestDegreeComponentInvariantStatement
import Definitions.hex_e5.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestDegreeComponentIrreducibleStatement
import Definitions.hex_3d.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterPartTensorSpanStatement
import Definitions.hex_9a.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleTensorInvariantSubspaceStatement
import Definitions.hex_e1.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KFixedIrreducibleLowestDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
open GlobalTheory.RealLift Formalism.BasicNotions.TH
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.KFixIrr
open Formalism.BasicNotions.TH

theorem P2M_GlobalTheory_KFixIrr_tprod_ne_zero__e09f993e7092 {ι V : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℂ V] (v : ι → V)
    (hv : ∀ w, v w ≠ 0) : PiTensorProduct.tprod ℂ v ≠ 0 := by sorry

alias «GlobalTheory».«KFixIrr».«tprod_ne_zero'» := P2M_GlobalTheory_KFixIrr_tprod_ne_zero__e09f993e7092
