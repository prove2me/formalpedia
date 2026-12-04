-- Prove2me | Theorems.hex_5f.hex_bb.Thm_GlobalTheory_SBSpan_IsBox_inf
-- name    : GlobalTheory.SBSpan.IsBox.inf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:23:52.985265+00:00
-- url     : https://prove2.me/theorems/5fbb5986-0b24-5369-975c-2777923351ab
-- title:
--   Is Box: inf
-- statement:
--   The Is Box construction uses the inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzBruhatFiniteAdelesMemSpanRestrictedProdu.lean#L71-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzBruhatFiniteAdelesMemSpanRestrictedProdu.lean#L71-L77

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9d.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatFiniteAdelesMemSpanRestrictedProdu
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.SBSpan
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.SBSpan.IsBox.inf {ι : Type} [Finite ι] {B : ι → ∀ v : Pl F, AddSubgroup (Fv F v)} (hB : ∀ j, IsBox (B j)) :
    IsBox (fun v => intG v ⊓ ⨅ j, B j v) := by sorry
