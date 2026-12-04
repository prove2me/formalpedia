-- Prove2me | Theorems.hex_ad.hex_2b.Thm_P2M_GlobalTheory_WeylFour_LocInv_continuous_psiAt__fe399ad37e8a
-- name    : P2M_GlobalTheory_WeylFour_LocInv_continuous_psiAt__fe399ad37e8a
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T19:21:07.651626+00:00
-- url     : https://prove2.me/theorems/ad2b1586-8fd6-58c7-a1c8-189410cb29c7
-- title:
--   P2 M Global Theory Weyl Four Loc Inv continuous psi At  fe399ad37e8a: P2 M Global Theory Weyl Four Loc Inv continuous psi At  fe399ad37e8a
-- statement:
--   The P2 M Global Theory Weyl Four Loc Inv continuous psi At  fe399ad37e8a construction uses the P2 M Global Theory Weyl Four Loc Inv continuous psi At  fe399ad37e8a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalFourierDoubleReflection.lean#L63-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalFourierDoubleReflection.lean#L63-L68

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

theorem P2M_GlobalTheory_WeylFour_LocInv_continuous_psiAt__fe399ad37e8a (ψ : AddChar (AF F) ℂ) (hψ : Continuous ψ) (v : Pl F) :
    Continuous (GlobalTheory.LatVac.psiAt ψ v) := by sorry

alias «GlobalTheory».«WeylFour».«LocInv».«continuous_psiAt'» := P2M_GlobalTheory_WeylFour_LocInv_continuous_psiAt__fe399ad37e8a
