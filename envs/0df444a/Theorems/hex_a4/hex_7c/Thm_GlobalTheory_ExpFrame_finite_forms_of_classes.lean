-- Prove2me | Theorems.hex_a4.hex_7c.Thm_GlobalTheory_ExpFrame_finite_forms_of_classes
-- name    : GlobalTheory.ExpFrame.finite_forms_of_classes
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T18:54:06.30104+00:00
-- url     : https://prove2.me/theorems/a47c3325-66bf-5991-a0fe-6428e87cf42b
-- title:
--   Exp Frame: finite forms of classes
-- statement:
--   The Exp Frame construction uses the finite forms of classes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModuleFiniteFrameLatticeForms.lean#L11-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModuleFiniteFrameLatticeForms.lean#L11-L24

import Mathlib
import Definitions.hex_20.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBlockOfOccurs
import Definitions.hex_59.hex_cd.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DepthNonnegative
import Definitions.hex_d6.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModuleFiniteFrameLatticeForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory.ExpFrame Formalism.CohomologicalDescent.DepthNonnegative Formalism.UG Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LD
open GlobalTheory GlobalTheory.ExpFrame

theorem GlobalTheory.ExpFrame.finite_forms_of_classes {O : Type} [CommRing O] {W : Type} [AddCommGroup W] [Module O W] [IsNoetherian O W]
    {G : Type} [Group G] (Γ K : Subgroup G) (ρ : Representation O K W)
    (h : ∃ S : Finset G, ∀ g, ∃ γ ∈ Γ, ∃ s ∈ S, ∃ κ ∈ K, g = γ * s * κ) : Module.Finite O (AMFK O Γ K ρ) := by sorry
