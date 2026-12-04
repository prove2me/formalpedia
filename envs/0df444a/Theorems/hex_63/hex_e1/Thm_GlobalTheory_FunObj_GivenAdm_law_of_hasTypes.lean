-- Prove2me | Theorems.hex_63.hex_e1.Thm_GlobalTheory_FunObj_GivenAdm_law_of_hasTypes
-- name    : GlobalTheory.FunObj.GivenAdm.law_of_hasTypes
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:16:45.0905+00:00
-- url     : https://prove2.me/theorems/63e17101-05c5-5e0c-a172-2b7acff3f131
-- title:
--   Given Adm: law of has Types
-- statement:
--   The Given Adm construction uses the law of has Types property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnderMemAndPlaceAboveEqOfMem.lean#L143-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnderMemAndPlaceAboveEqOfMem.lean#L143-L154

import Mathlib
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Definitions.hex_b4.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnderMemAndPlaceAboveEqOfMem
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.GivenAdm
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

theorem GlobalTheory.FunObj.GivenAdm.law_of_hasTypes {ν : kˣ →* ℂˣ} {P' : TypeDatum k a} {P : TypeDatum k b} {Φ : Matrix b a k → ℂ}
    (H : HasTypes ν P'.toLevel P.toLevel Φ) (g : P'.J) (h : P.J) (x : Matrix b a k) :
    (ν (gdet (g : GL a k)) : ℂ) * ((ν (gdet (h : GL b k)))⁻¹ : ℂˣ) * Φ (((h : GL b k)⁻¹).val * x * (g : GL a k).val) =
      ((P'.lam g / P.lam h : ℂˣ) : ℂ) * Φ x := by sorry
