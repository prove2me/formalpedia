-- Prove2me | Theorems.hex_77.hex_c9.Thm_GlobalTheory_SBSpan_locInd_eventually
-- name    : GlobalTheory.SBSpan.locInd_eventually
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T10:44:51.024914+00:00
-- url     : https://prove2.me/theorems/77c90dcf-5a84-5bbd-b611-feb49fbdd9e5
-- title:
--   SBSpan: loc Ind eventually
-- statement:
--   The SBSpan construction uses the loc Ind eventually property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzBruhatFiniteAdelesMemSpanRestrictedProdu.lean#L172-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzBruhatFiniteAdelesMemSpanRestrictedProdu.lean#L172-L182

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9d.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatFiniteAdelesMemSpanRestrictedProdu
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

theorem GlobalTheory.SBSpan.locInd_eventually {B : ∀ v : Pl F, AddSubgroup (Fv F v)} (hB : IsBox B) {κ : Type} [Finite κ]
    (r : κ → Af F) : ∀ᶠ v in cofinite,
      locInd B r v = Set.indicator {x | ∀ i, x i ∈ v.adicCompletionIntegers F} 1 := by sorry
