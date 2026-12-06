-- Prove2me | Theorems.hex_64.hex_ef.Thm_GlobalTheory_FockDegPf_heisOp_totalDegree_le
-- name    : GlobalTheory.FockDegPf.heisOp_totalDegree_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:42:01.413647+00:00
-- url     : https://prove2.me/theorems/64ef15a6-e381-55e2-93b9-2aa73519b101
-- title:
--   Fock Deg Pf: heis Op total Degree le
-- statement:
--   The Fock Deg Pf construction uses the heis Op total Degree le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanThetaPolynomialLiftExists.lean#L41-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanThetaPolynomialLiftExists.lean#L41-L67

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_59.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KStab
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_99.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KEqOnId
import Definitions.hex_f3.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixPartEqBotOfLt
import Definitions.hex_8f.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemDegLE
import Definitions.hex_6e.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialSpaceEqFockImageOfArchLaws
import Definitions.hex_44.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeSuccSpanMultiplicationStatement
import Definitions.hex_bb.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanThetaPolynomialLiftExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
open GlobalTheory.RealLift Formalism.BasicNotions.TH
open scoped Classical
open GlobalTheory GlobalTheory.FockDegPf
open GlobalTheory.RealLift.PolRangePf GlobalTheory.KFixIrr

theorem GlobalTheory.FockDegPf.heisOp_totalDegree_le {P Q R S : ℕ} (c : Matrix (Ix P Q) (Ix R S) ℂ) (g : Formalism.BasicNotions.TH.Pol P Q R S) :
    (heisOp c g).totalDegree ≤ g.totalDegree + 1 := by sorry
