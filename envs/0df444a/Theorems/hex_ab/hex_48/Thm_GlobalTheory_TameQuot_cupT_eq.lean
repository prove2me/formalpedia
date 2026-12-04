-- Prove2me | Theorems.hex_ab.hex_48.Thm_GlobalTheory_TameQuot_cupT_eq
-- name    : GlobalTheory.TameQuot.cupT_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:45:20.870756+00:00
-- url     : https://prove2.me/theorems/ab487f88-e732-5b9c-a72e-adc504790bb9
-- title:
--   Tame Quot: cup T eq
-- statement:
--   The Tame Quot construction uses the cup T eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/ExistsCoprimePowOfMemIneKer.lean#L973-L990
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/ExistsCoprimePowOfMemIneKer.lean#L973-L990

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
variable (hμ : ∀ g : Dec (F := F) A, cycMod F Ω l n g.1 = 1)
include hμ

theorem GlobalTheory.TameQuot.cupT_eq (hA : IsPlaceOver A v) (hl : ((l : ℕ) : 𝓞 F) ∉ v.asIdeal)
    {κ : Z1 (trivDec F A l n)} (hκ : ∃ σ : Dec (F := F) A, σ.1 ∈ Ine (F := F) A ∧ IsUnit (κ.1 σ))
    (z : Z1 (trivDec F A l n)) : ∃ b : ZMod (l ^ n),
      (∀ g : Dec (F := F) A, g.1 ∈ Ine (F := F) A → z.1 g = b * κ.1 g) ∧
      ∀ y : Z1 (trivDec F A l n), (∀ g : Dec (F := F) A, g.1 ∈ Ine (F := F) A → y.1 g = 0) →
        cupT hμ z y = -(b • cupT hμ y κ) := by sorry
