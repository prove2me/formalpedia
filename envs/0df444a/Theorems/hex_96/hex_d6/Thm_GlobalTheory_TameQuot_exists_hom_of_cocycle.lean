-- Prove2me | Theorems.hex_96.hex_d6.Thm_GlobalTheory_TameQuot_exists_hom_of_cocycle
-- name    : GlobalTheory.TameQuot.exists_hom_of_cocycle
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:50:36.278168+00:00
-- url     : https://prove2.me/theorems/96d623b7-0af1-58d5-ba12-3bfe7dd0843d
-- title:
--   Tame Quot: exists hom of cocycle
-- statement:
--   The Tame Quot construction uses the exists hom of cocycle property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/ExistsCoprimePowOfMemIneKer.lean#L14-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/ExistsCoprimePowOfMemIneKer.lean#L14-L71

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

theorem GlobalTheory.TameQuot.exists_hom_of_cocycle : ∀ (D H : Type) [Group D] [Group H] (N M q : ℕ), 0 < N → 0 < M → ∀ (κ : D → ZMod N) (χ : D →* (ZMod N)ˣ) (d : D →* Multiplicative (ZMod M)) (φ : D) (a c : H), (∀ g h, κ (g * h) = κ g + (χ g : ZMod N) * κ h) → d φ = Multiplicative.ofAdd 1 → (χ φ : ZMod N) = (q : ZMod N) → κ (φ ^ M) = 0 → (∀ g, d g = 1 → χ g = 1) → c ^ N = 1 → a ^ M = 1 → a * c * a⁻¹ = c ^ q → ∃ f : D →* H, f φ = a ∧ ∀ g, d g = 1 → f g = c ^ (κ g).val := by sorry
