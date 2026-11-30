-- Prove2me | Theorems.hex_4b.hex_79.Thm_GlobalTheory_LocGL_IsCosocle_equiv_of_surjective
-- name    : GlobalTheory.LocGL.IsCosocle.equiv_of_surjective
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:07:53.498684+00:00
-- url     : https://prove2.me/theorems/4b79d93e-5766-4d2b-8429-8cf25381c810
-- title:
--   Is Cosocle: equiv of surjective
-- statement:
--   The Is Cosocle construction uses the equiv of surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/NonemptyEquivOfRangeEq.lean#L233-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/NonemptyEquivOfRangeEq.lean#L233-L237

import Mathlib
import Definitions.hex_8f.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NotInSupportOfSubsingleton
import Definitions.hex_fa.hex_be.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ValuationDetOfMemKO
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCuspidalIffCompositions
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_4e.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivOfRangeEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL
open GlobalTheory.Parabolic (Embeds isIrreducible_of_equiv mem_fixed)
open GlobalTheory GlobalTheory.LocGL
variable {G H M V W X : Type} [Group G] [Group H] [Group M] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X]

theorem GlobalTheory.LocGL.IsCosocle.equiv_of_surjective {σ : Representation ℂ G W} {τ : Representation ℂ G X} {π : Representation ℂ G V}
    (h : IsCosocle σ π) (hτ : τ.IsIrreducible) (g : π.IntertwiningMap τ) (hg : Function.Surjective g) :
    Nonempty (τ.Equiv σ) := by sorry
