-- Prove2me | Theorems.hex_ae.hex_0e.Thm_GlobalTheory_FockAlg_MinSecond_ofType_equiv
-- name    : GlobalTheory.FockAlg.MinSecond.ofType_equiv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:41:38.618562+00:00
-- url     : https://prove2.me/theorems/ae0e323a-fa5c-5358-8665-121f94d55f23
-- title:
--   Min Second: of Type equiv
-- statement:
--   The Min Second construction uses the of Type equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockMinimalKTypeSecondMember.lean#L32-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockMinimalKTypeSecondMember.lean#L32-L42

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

theorem GlobalTheory.FockAlg.MinSecond.ofType_equiv (e : V ≃ₗ[ℂ] W) (a : Mat p q →ₗ[ℂ] Module.End ℂ V)
    (b : Mat p q →ₗ[ℂ] Module.End ℂ W) (h : ∀ Z v, e (a Z v) = b Z (e v))
    (μ : Ix p q → ℚ) (v : V) (hv : OfType a μ v) : OfType b μ (e v) := by sorry
