-- Prove2me | Theorems.hex_9a.hex_61.Thm_GlobalTheory_Stage1_stage1
-- name    : GlobalTheory.Stage1.stage1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T01:33:57.925345+00:00
-- url     : https://prove2.me/theorems/9a6194bc-6af8-5028-9568-cd13df5585cf
-- title:
--   Stage1: stage1
-- statement:
--   The Stage1 construction uses the stage1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MultiplicityOneGivesUnitEquiv.lean#L21-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MultiplicityOneGivesUnitEquiv.lean#L21-L34

import Mathlib
import Definitions.hex_de.hex_43.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LatticeFramesOfHyps
import Definitions.hex_af.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RegularisedSiegelWeilFirstTerm
import Definitions.hex_fc.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Hypotheses2
import Definitions.hex_6c.hex_e8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelEisensteinContinuationOfDoublingMethod_c7975a4d50dc59a4
import Definitions.hex_bb.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertJunkColIn3
import Definitions.hex_ae.hex_31.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeOperatorsRowsLiftsRationalAdjointClosed
import Definitions.hex_dd.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GUnitOfModels
import Definitions.hex_a2.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PGEquivOfBaseW
import Definitions.hex_3e.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointLiftRangeLeGoodBlockEigenspaces
import Definitions.hex_6a.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicityOneGivesLiftDataStatement
import Definitions.hex_57.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaLiftTheoremAPublishedHypothesesStatement
import Definitions.hex_36.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaLiftTheoremBPublishedHypothesesStatement
import Definitions.hex_3a.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicityOneGivesUnitEquiv
import Theorems.hex_42.hex_a9.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_zs
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_03.hex_68.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_PLat_fam
import Theorems.hex_4d.hex_d5.Thm_GlobalTheory_ArcPull_IsFibreIso_fam
import Theorems.hex_09.hex_27.Thm_P2M_GlobalTheory_JointHarm_Minor_what__15a22b439849
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.L2.Pj Formalism.IndefR.FWT
open scoped TensorProduct InnerProductSpace Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PrimIn
open GlobalTheory GlobalTheory.Stage1

theorem GlobalTheory.Stage1.stage1 : Hypotheses3 → ∀ {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T0 : Type} {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T0 D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat3 D A3 Ks) (F : Face3 D A3), TiesB R F → GlobalTheory.CuspMult.MultEq R.toRealDat → ((∀ t, (A3.A.fam.R t).OkH ∧ (A3.rowI t).InertRationalAdjoint) ∧ (∀ j t, (A3.A.fam.L j t).OkH ∧ (A3.liftI j t).InertRationalAdjoint)) ∧ R.PGUnit F ∧ R.PGEquiv F ∧ (R.toCx3 F).zs.InBlock ∧ R.PThmA ∧ R.PThmB := by sorry
