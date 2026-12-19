-- Prove2me | Theorems.hex_8e.hex_85.Thm_GlobalTheory_Ord2_exists_limit_coef
-- name    : GlobalTheory.Ord2.exists_limit_coef
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T11:44:41.054687+00:00
-- url     : https://prove2.me/theorems/8e857da0-e4bd-562d-b96b-c6b157e3103b
-- title:
--   Ord2: exists limit coef
-- statement:
--   The Ord2 construction uses the exists limit coef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsIntegralLimitCompatibleModPrimePow.lean#L54-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsIntegralLimitCompatibleModPrimePow.lean#L54-L77

import Definitions.hex_14.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EqZeroOfForallNormLe
import Definitions.hex_0a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegralLimitCompatibleModPrimePow
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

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
noncomputable section
open GlobalTheory GlobalTheory.Ord2
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.Ord2.exists_limit_coef : ∀ (l : ℕ) [Fact l.Prime] (c : Coef l) (X : Type) (a : ℕ → X → Qbar l),
    (∀ n x, a n x ∈ c.O) → (∀ n x, Cg n (a (n + 1) x) (a n x)) →
    ∃ z : X → Qbar l, (∀ x, z x ∈ c.O) ∧ ∀ n x, Cg n (z x) (a n x) := by sorry
