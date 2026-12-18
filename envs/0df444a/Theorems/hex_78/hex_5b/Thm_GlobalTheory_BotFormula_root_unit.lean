-- Prove2me | Theorems.hex_78.hex_5b.Thm_GlobalTheory_BotFormula_root_unit
-- name    : GlobalTheory.BotFormula.root_unit
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T03:36:50.411629+00:00
-- url     : https://prove2.me/theorems/785b6607-23b8-5c12-b7fc-423c546f1022
-- title:
--   Bot Formula: root unit
-- statement:
--   The Bot Formula construction uses the root unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BottomTriangleConstantNormalized.lean#L20-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BottomTriangleConstantNormalized.lean#L20-L30

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_8f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinPt
import Definitions.hex_58.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBottomTriplePeriodConstStatement
import Definitions.hex_50.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBottomTriplePeriodConstDualStatement
import Definitions.hex_17.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstantTripleCoefficientStatement
import Definitions.hex_77.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdelicPointUnitaryGroupGramOneStatement
import Definitions.hex_5d.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottomTriangleRootOfUnityTwistStatement
import Definitions.hex_cf.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottomTriangleConstantNormalized
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField Finset
open Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts
open Formalism.DivisionValues (vw)
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.NormSum (Pair Tup)
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.BotFormula.root_unit {ζ : ℂ} {n : ℕ} (hn : 0 < n) (h : ζ ^ n = 1) :
    ζ ≠ 0 ∧ ζ ∈ Qbar ∧ ∀ (p : ℕ) [Fact p.Prime] (lam : Qbar →+* ℂ_[p]), ‖lamC lam ζ‖ = 1 := by sorry
