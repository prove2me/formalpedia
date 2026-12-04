-- Prove2me | Theorems.hex_54.hex_3f.Thm_GlobalTheory_TameQuot_isProGen_iff_isUnit
-- name    : GlobalTheory.TameQuot.isProGen_iff_isUnit
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T22:29:53.325697+00:00
-- url     : https://prove2.me/theorems/543fbf63-605e-5847-92bd-e417542e7e89
-- title:
--   Tame Quot: is Pro Gen iff is Unit
-- statement:
--   The Tame Quot construction uses the is Pro Gen iff is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/ExistsCoprimePowOfMemIneKer.lean#L73-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/ExistsCoprimePowOfMemIneKer.lean#L73-L121

import Mathlib
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_87.hex_94.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WeilDeligneParamMonodromyEqZeroIff
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_c7.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationPowApplyDivSubOneLt
import Definitions.hex_9c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowCardEq
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.TameQuot
open GlobalTheory GlobalTheory.TameQuot
open GlobalTheory.WeilDeligne

theorem GlobalTheory.TameQuot.isProGen_iff_isUnit : ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (l : ℕ) [Fact l.Prime] (A : ValuationSubring Ω) (t : Ine (F := F) A →* Multiplicative ℤ_[l]), Continuous t → Function.Surjective t → (∀ σ : Ine (F := F) A, t σ = 1 ↔ (σ : G F Ω) ∈ ineKer F A l) → ∀ γ : Ine (F := F) A, IsProGen F A l (γ : G F Ω) ↔ IsUnit (t γ).toAdd := by sorry
