-- Prove2me | Theorems.hex_be.hex_0a.Thm_GlobalTheory_TameQuot_tame_symbol_formula
-- name    : GlobalTheory.TameQuot.tame_symbol_formula
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:50:49.282063+00:00
-- url     : https://prove2.me/theorems/be0ae4fa-ed93-5c12-a2a8-0c8945d34cca
-- title:
--   Tame Quot: tame symbol formula
-- statement:
--   The Tame Quot construction uses the tame symbol formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/ExistsCoprimePowOfMemIneKer.lean#L994-L1022
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/ExistsCoprimePowOfMemIneKer.lean#L994-L1022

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
noncomputable section
set_option linter.unusedSectionVars false
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
  {l : ℕ} [Fact l.Prime] {n : ℕ} {A : ValuationSubring Ω} {v : HeightOneSpectrum (𝓞 F)}

theorem GlobalTheory.TameQuot.tame_symbol_formula (hA : IsPlaceOver A v) (hl : ((l : ℕ) : 𝓞 F) ∉ v.asIdeal)
    (hq : normV v ≡ 1 [MOD l ^ n]) {ζ x : Ω} (hζ : IsPrimitiveRoot ζ (l ^ n))
    (hx : IsUnifRoot v (l ^ n) x) {γ : Dec (F := F) A} {c : ZMod (l ^ n)}
    (hγ : (γ : G F Ω) ∈ Ine (F := F) A) (hc : (γ : G F Ω) x = ζ ^ c.val * x) :
    (IsProGen F A l (γ : G F Ω) → IsUnit c) ∧
      ∀ inv : H2 (muDec F A l n) →ₗ[ZMod (l ^ n)] ZMod (l ^ n), IsInvariantMap A v ζ inv →
      ∀ φ : Dec (F := F) A, IsFrob A (normV v) (φ : G F Ω) →
      ∀ (z : Z1 (trivDec F A l n)) (y : Z1 (muDec F A l n)),
        (Submodule.Quotient.mk y : H1 (muDec F A l n)) ∈
          H1ur (muDec F A l n) ((Ine (F := F) A).subgroupOf (Dec (F := F) A)) →
        c * inv (cupMu F A l n (Submodule.Quotient.mk z) (Submodule.Quotient.mk y)) =
          -(z.1 γ * y.1 φ) := by sorry
