-- Prove2me | Theorems.hex_8c.hex_76.Thm_P2M_GlobalTheory_RealLift_PolRangePf_atPl_smul__b32781f34f26
-- name    : P2M_GlobalTheory_RealLift_PolRangePf_atPl_smul__b32781f34f26
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T16:38:05.527631+00:00
-- url     : https://prove2.me/theorems/8c76b929-a584-5f67-b993-42e277d4b500
-- title:
--   P2 M Global Theory Real Lift Pol Range Pf at Pl smul  b32781f34f26: P2 M Global Theory Real Lift Pol Range Pf at Pl smul  b32781f34f26
-- statement:
--   The P2 M Global Theory Real Lift Pol Range Pf at Pl smul  b32781f34f26 construction uses the P2 M Global Theory Real Lift Pol Range Pf at Pl smul  b32781f34f26 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockPolynomialSpaceEqFockImageOfArchLaws.lean#L26-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockPolynomialSpaceEqFockImageOfArchLaws.lean#L26-L27

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_48.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchimedeanAdeleCMPrescribedEmbeddingValueStatement
import Definitions.hex_6a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockVariableMultiplicationMemSpanHeisenbergOperaStatement
import Definitions.hex_08.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PiTensorMvPolynomialSubmoduleEqTopOfOneMulXStatement
import Definitions.hex_7d.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHeisenbergOperatorISignatureConjApplyOneStatement
import Definitions.hex_6e.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialSpaceEqFockImageOfArchLaws
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory GlobalTheory.RealLift GlobalTheory.RealLift.PolRangePf
variable {ι : Type} [Fintype ι] [DecidableEq ι] {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]

theorem P2M_GlobalTheory_RealLift_PolRangePf_atPl_smul__b32781f34f26 (w : ι) (c : ℂ) (L : Module.End ℂ (V w)) : atPl w (c • L) = c • atPl w L := by sorry

alias «GlobalTheory».«RealLift».«PolRangePf».«atPl_smul'» := P2M_GlobalTheory_RealLift_PolRangePf_atPl_smul__b32781f34f26
