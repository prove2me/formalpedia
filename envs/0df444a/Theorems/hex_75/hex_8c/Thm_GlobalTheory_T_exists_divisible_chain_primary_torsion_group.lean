-- Prove2me | Theorems.hex_75.hex_8c.Thm_GlobalTheory_T_exists_divisible_chain_primary_torsion_group
-- name    : GlobalTheory.T.exists_divisible_chain_primary_torsion_group
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T13:10:27.301247+00:00
-- url     : https://prove2.me/theorems/758c4b6d-1ec3-5659-9f8e-a709456e066d
-- title:
--   T: exists divisible chain primary torsion group
-- statement:
--   The T construction uses the exists divisible chain primary torsion group property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDivisibleChainPrimaryTorsionGroupStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDivisibleChainPrimaryTorsionGroupStatement.lean#L7-L8

import Mathlib
import Definitions.hex_b2.hex_58.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDivisibleChainPrimaryTorsionGroup
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_02.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDivisibleChainPrimaryTorsionGroupStatement
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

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

theorem GlobalTheory.T.exists_divisible_chain_primary_torsion_group : ∀ (l : ℕ) [Fact l.Prime] (X : Type) [AddCommGroup X], (∀ x : X, ∃ n : ℕ, l ^ n • x = 0) → Finite {x : X // l • x = 0} → (∀ m : ℕ, ∃ x : X, l ^ m • x ≠ 0) → ∃ x : ℕ → X, x 0 ≠ 0 ∧ ∀ n, l • x (n + 1) = x n := by sorry
