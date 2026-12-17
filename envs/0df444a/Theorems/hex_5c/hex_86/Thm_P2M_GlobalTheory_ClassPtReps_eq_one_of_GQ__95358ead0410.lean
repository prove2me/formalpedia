-- Prove2me | Theorems.hex_5c.hex_86.Thm_P2M_GlobalTheory_ClassPtReps_eq_one_of_GQ__95358ead0410
-- name    : P2M_GlobalTheory_ClassPtReps_eq_one_of_GQ__95358ead0410
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:05:25.608486+00:00
-- url     : https://prove2.me/theorems/5c860015-aa0d-5a73-99ca-61dc01614bb7
-- title:
--   P2 M Global Theory Class Pt Reps eq one of GQ  95358ead0410: P2 M Global Theory Class Pt Reps eq one of GQ  95358ead0410
-- statement:
--   The P2 M Global Theory Class Pt Reps eq one of GQ  95358ead0410 construction uses the P2 M Global Theory Class Pt Reps eq one of GQ  95358ead0410 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LastSpaceMovedLevelClassPointsRepresentatives.lean#L65-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LastSpaceMovedLevelClassPointsRepresentatives.lean#L65-L67

import Mathlib
import Definitions.hex_b2.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrcSingleApply
import Definitions.hex_e4.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegralDefiniteQuotientEqClassSum
import Definitions.hex_40.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ForallEventuallyFinLocIff
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_ff.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastSpaceMovedLevelClassPointsRepresentatives
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.L2.Forms Formalism.L2.Ker
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.KJInf GlobalTheory.SeeSaw GlobalTheory.Fam GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.ClassPtReps
variable {D : D7}

theorem P2M_GlobalTheory_ClassPtReps_eq_one_of_GQ__95358ead0410 {V : HSp D} {n : ℕ} (hn : V.rank = n) {γ : GA D V} (hγ : γ ∈ GQ V) (h1 : finM V hn γ = 1) : γ = 1 := by sorry

alias «GlobalTheory».«ClassPtReps».«eq_one_of_GQ'» := P2M_GlobalTheory_ClassPtReps_eq_one_of_GQ__95358ead0410
