-- Prove2me | Theorems.hex_5a.hex_24.Thm_GlobalTheory_prod_maximal_mem_nonZeroDivisors
-- name    : GlobalTheory.prod_maximal_mem_nonZeroDivisors
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:19:54.48503+00:00
-- url     : https://prove2.me/theorems/5a2415a6-ec96-4dd6-aea6-42cf315d09a4
-- title:
--   Global Theory: prod maximal mem non Zero Divisors
-- statement:
--   The Global Theory construction uses the prod maximal mem non Zero Divisors property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FunctionFieldClassGroupPowers.lean#L24-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FunctionFieldClassGroupPowers.lean#L24-L33

import Mathlib
import Definitions.hex_9c.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DegreeCountMaximalIdealGeneratesProductStatement
import Definitions.hex_87.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFormalDeformationPowerSeriesSolutionStatement
import Definitions.hex_01.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLinearSystemMaximalDegreeFactorizationStatement
import Definitions.hex_5b.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpecialiseGenericSolutionAlmostAllPointsStatement
import Definitions.hex_cd.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FunctionFieldClassGroupPowers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory

theorem GlobalTheory.prod_maximal_mem_nonZeroDivisors {A : Type} [CommRing A] [IsDedekindDomain A]
    {I : Type} [Fintype I] (Q : I → Ideal A) (hQ : ∀ i, (Q i).IsMaximal)
    (P₀ : Ideal A) (hP₀ : P₀.IsMaximal) (h₀ : P₀ ≠ ⊥) :
    (∏ i, Q i) ∈ nonZeroDivisors (Ideal A) := by sorry
