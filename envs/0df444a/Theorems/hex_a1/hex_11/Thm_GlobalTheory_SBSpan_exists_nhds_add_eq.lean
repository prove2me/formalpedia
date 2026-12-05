-- Prove2me | Theorems.hex_a1.hex_11.Thm_GlobalTheory_SBSpan_exists_nhds_add_eq
-- name    : GlobalTheory.SBSpan.exists_nhds_add_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T10:44:08.012602+00:00
-- url     : https://prove2.me/theorems/a1118ff1-5ba4-54fb-b058-ef2a7ec78628
-- title:
--   SBSpan: exists nhds add eq
-- statement:
--   The SBSpan construction uses the exists nhds add eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzBruhatFiniteAdelesMemSpanRestrictedProdu.lean#L107-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzBruhatFiniteAdelesMemSpanRestrictedProdu.lean#L107-L140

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

theorem GlobalTheory.SBSpan.exists_nhds_add_eq {X : Type} [TopologicalSpace X] [AddCommGroup X] [IsTopologicalAddGroup X] {g : X → ℂ}
    (hg : g ∈ SB X) : ∃ V ∈ 𝓝 (0 : X), ∀ y, ∀ z ∈ V, g (y + z) = g y := by sorry
