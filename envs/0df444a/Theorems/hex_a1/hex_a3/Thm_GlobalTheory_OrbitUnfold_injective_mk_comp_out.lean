-- Prove2me | Theorems.hex_a1.hex_a3.Thm_GlobalTheory_OrbitUnfold_injective_mk_comp_out
-- name    : GlobalTheory.OrbitUnfold.injective_mk_comp_out
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:47:29.784619+00:00
-- url     : https://prove2.me/theorems/a1a3cf60-ffdc-5107-a494-4ac71cca3c88
-- title:
--   Orbit Unfold: injective mk comp out
-- statement:
--   The Orbit Unfold construction uses the injective mk comp out property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrbitSumsOverConjugacyClasses.lean#L16-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrbitSumsOverConjugacyClasses.lean#L16-L28

import Mathlib
import Definitions.hex_32.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumOrbitsEqFinsumConjClasses
import Definitions.hex_b9.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitSumsOverConjugacyClasses
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MulAction
open GlobalTheory GlobalTheory.OrbitUnfold
variable {G Y Y' : Type} [Group G] [MulAction G Y] [MulAction G Y']

theorem GlobalTheory.OrbitUnfold.injective_mk_comp_out (i : Y' → Y) (hi : Function.Injective i)
    (heq : ∀ (η : G) (y : Y'), i (η • y) = η • i y) :
    Function.Injective (fun o : orbitRel.Quotient G Y' =>
      (Quotient.mk (orbitRel G Y) (i (Quotient.out o)) : orbitRel.Quotient G Y)) := by sorry
