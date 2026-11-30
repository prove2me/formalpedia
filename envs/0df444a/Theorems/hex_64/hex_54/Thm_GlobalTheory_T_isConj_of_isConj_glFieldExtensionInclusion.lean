-- Prove2me | Theorems.hex_64.hex_54.Thm_GlobalTheory_T_isConj_of_isConj_glFieldExtensionInclusion
-- name    : GlobalTheory.T.isConj_of_isConj_glFieldExtensionInclusion
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:24:59.828478+00:00
-- url     : https://prove2.me/theorems/64546fac-c5bf-5743-8eb0-095d0d44a9b2
-- title:
--   T: is Conj of is Conj gl Field Extension Inclusion
-- statement:
--   The T construction uses the is Conj of is Conj gl Field Extension Inclusion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsConjOfIsConjGlFieldExtensionInclusionStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsConjOfIsConjGlFieldExtensionInclusionStatement.lean#L7-L8

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConjOfIsConjGlFieldExtensionInclusion
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_eb.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConjOfIsConjGlFieldExtensionInclusionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isConj_of_isConj_glFieldExtensionInclusion : ∀ (F F' : Type) [Field F] [Field F'] [Algebra F F'] [Finite F'] (n : ℕ) (γ γ' : GL (Fin n) F), IsConj (incl F F' n γ) (incl F F' n γ') → IsConj γ γ' := by sorry
