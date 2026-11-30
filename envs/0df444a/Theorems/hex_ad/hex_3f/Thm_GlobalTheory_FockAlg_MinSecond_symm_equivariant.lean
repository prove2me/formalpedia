-- Prove2me | Theorems.hex_ad.hex_3f.Thm_GlobalTheory_FockAlg_MinSecond_symm_equivariant
-- name    : GlobalTheory.FockAlg.MinSecond.symm_equivariant
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:23:07.337259+00:00
-- url     : https://prove2.me/theorems/ad3f2354-68a1-5129-bf2a-5ca99d0a83c5
-- title:
--   Min Second: symm equivariant
-- statement:
--   The Min Second construction uses the symm equivariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockMinimalKTypeSecondMember.lean#L26-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockMinimalKTypeSecondMember.lean#L26-L30

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_e0.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinFirstStatement
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDualPairSwapSymmetryStatement
import Definitions.hex_ff.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockMinimalKTypeSecondMember
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
open GlobalTheory GlobalTheory.FockAlg GlobalTheory.FockAlg.MinSecond
variable {p q : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem GlobalTheory.FockAlg.MinSecond.symm_equivariant (e : V ≃ₗ[ℂ] W) (a : Mat p q →ₗ[ℂ] Module.End ℂ V)
    (b : Mat p q →ₗ[ℂ] Module.End ℂ W) (h : ∀ Z v, e (a Z v) = b Z (e v)) (Z : Mat p q) (w : W) :
    e.symm (b Z w) = a Z (e.symm w) := by sorry
