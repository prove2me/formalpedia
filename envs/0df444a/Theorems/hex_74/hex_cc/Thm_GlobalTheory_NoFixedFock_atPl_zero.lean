-- Prove2me | Theorems.hex_74.hex_cc.Thm_GlobalTheory_NoFixedFock_atPl_zero
-- name    : GlobalTheory.NoFixedFock.atPl_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:13:21.861187+00:00
-- url     : https://prove2.me/theorems/74ccf5b7-9665-5d96-9b40-8741f8d085ec
-- title:
--   No Fixed Fock: at Pl zero
-- statement:
--   The No Fixed Fock construction uses the at Pl zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AnisotropicThetaLiftRestriction.lean#L41-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AnisotropicThetaLiftRestriction.lean#L41-L45

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnisotropicGoodModelDescent
import Definitions.hex_1d.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsArchimedeanMatricesTriple
import Definitions.hex_4f.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOneParameterInUnitaryArchimedeanMaxCompact
import Definitions.hex_f1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchActionReadingsCompatible
import Definitions.hex_fa.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionVanishingStatement
import Definitions.hex_53.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorPlaceActionInjectiveStatement
import Definitions.hex_7c.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnisotropicThetaLiftRestriction
import Theorems.hex_0e.hex_d2.Thm_GlobalTheory_RealLift_QuadFock_atPl_zero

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.NoFixedFock
open Formalism.BasicNotions.TH GlobalTheory.RealLift
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.NoFixedFock.atPl_zero {ι : Type} [Fintype ι] [DecidableEq ι] {V : Type} [AddCommGroup V] [Module ℂ V] (w : ι) :
    GlobalTheory.RealLift.atPl (V := fun _ : ι => V) w 0 = 0 := by sorry
