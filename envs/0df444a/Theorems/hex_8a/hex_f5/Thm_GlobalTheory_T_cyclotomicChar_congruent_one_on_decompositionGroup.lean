-- Prove2me | Theorems.hex_8a.hex_f5.Thm_GlobalTheory_T_cyclotomicChar_congruent_one_on_decompositionGroup
-- name    : GlobalTheory.T.cyclotomicChar_congruent_one_on_decompositionGroup
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T11:34:09.016134+00:00
-- url     : https://prove2.me/theorems/8af56f28-f4d1-5c6e-8440-f18ba5e58112
-- title:
--   T: cyclotomic Char congruent one on decomposition Group
-- statement:
--   The T construction uses the cyclotomic Char congruent one on decomposition Group property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CyclotomicCharCongruentOneOnDecompositionGroupStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CyclotomicCharCongruentOneOnDecompositionGroupStatement.lean#L7-L8

import Mathlib
import Definitions.hex_6e.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CyclotomicCharCongruentOneOnDecompositionGroup
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_02.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CyclotomicCharCongruentOneOnDecompositionGroupStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cyclotomicChar_congruent_one_on_decompositionGroup : ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (n : ℕ) (w : Pl) (B : ValuationSubring Ω), IsPlaceOver B w → l ^ n ∣ normV w - 1 → 1 ≤ n → ∀ σ ∈ Dec (F := ℚ) B, Cg n (eps l σ) 1 := by sorry
