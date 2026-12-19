-- Prove2me | Theorems.hex_99.hex_0f.Thm_GlobalTheory_Ord2_DivChain_exists_divisible_chain
-- name    : GlobalTheory.Ord2.DivChain.exists_divisible_chain
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T11:31:35.938378+00:00
-- url     : https://prove2.me/theorems/990f0365-05ee-5a1b-9593-ef3328d5f1ba
-- title:
--   Div Chain: exists divisible chain
-- statement:
--   The Div Chain construction uses the exists divisible chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDivisibleChainPrimaryTorsionGroup.lean#L81-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDivisibleChainPrimaryTorsionGroup.lean#L81-L90

import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_b2.hex_58.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDivisibleChainPrimaryTorsionGroup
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
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.DivChain

theorem GlobalTheory.Ord2.DivChain.exists_divisible_chain : ∀ (l : ℕ) [Fact l.Prime] (X : Type) [AddCommGroup X],
    (∀ x : X, ∃ n : ℕ, l ^ n • x = 0) → Finite {x : X // l • x = 0} →
    (∀ m : ℕ, ∃ x : X, l ^ m • x ≠ 0) → ∃ x : ℕ → X, x 0 ≠ 0 ∧ ∀ n, l • x (n + 1) = x n := by sorry
