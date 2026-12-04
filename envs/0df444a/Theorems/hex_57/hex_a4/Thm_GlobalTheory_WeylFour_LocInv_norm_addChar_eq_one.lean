-- Prove2me | Theorems.hex_57.hex_a4.Thm_GlobalTheory_WeylFour_LocInv_norm_addChar_eq_one
-- name    : GlobalTheory.WeylFour.LocInv.norm_addChar_eq_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T19:21:07.12348+00:00
-- url     : https://prove2.me/theorems/57a44d94-29a8-5feb-911a-af916cff483e
-- title:
--   Loc Inv: norm add Char eq one
-- statement:
--   The Loc Inv construction uses the norm add Char eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalFourierDoubleReflection.lean#L22-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalFourierDoubleReflection.lean#L22-L49

import Mathlib
import Definitions.hex_72.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSelfDualFor
import Definitions.hex_28.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsSelfDualOfHasConductor
import Definitions.hex_7b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierTransformInversionLocalFieldPi
import Definitions.hex_bb.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFourierDoubleReflection
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.WeylFour
open scoped GlobalTheory.VacAny
noncomputable section
open GlobalTheory GlobalTheory.WeylFour GlobalTheory.WeylFour.LocInv
variable {F : Type} [Field F] [NumberField F]
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
attribute [local instance] GlobalTheory.WeylFour.LocInv.borelFvLoc
open GlobalTheory.SplitWeil

theorem GlobalTheory.WeylFour.LocInv.norm_addChar_eq_one {v : Pl F} (χ : AddChar (Fv F v) ℂ) (hχ : Continuous χ) (x : Fv F v) :
    ‖χ x‖ = 1 := by sorry
