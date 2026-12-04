-- Prove2me | Theorems.hex_81.hex_96.Thm_GlobalTheory_TameQuot_kummer_eq_on_Ine
-- name    : GlobalTheory.TameQuot.kummer_eq_on_Ine
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:50:46.667718+00:00
-- url     : https://prove2.me/theorems/81961972-154b-5e9e-a0a3-f35152ccd18c
-- title:
--   Tame Quot: kummer eq on Ine
-- statement:
--   The Tame Quot construction uses the kummer eq on Ine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/ExistsCoprimePowOfMemIneKer.lean#L884-L908
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/ExistsCoprimePowOfMemIneKer.lean#L884-L908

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

theorem GlobalTheory.TameQuot.kummer_eq_on_Ine (hA : IsPlaceOver A v) (hl : ((l : ℕ) : 𝓞 F) ∉ v.asIdeal) {ζ x x' : Ω}
    (hζ : IsPrimitiveRoot ζ (l ^ n)) (hx : IsUnifRoot v (l ^ n) x) (hx' : IsUnifRoot v (l ^ n) x')
    {σ : G F Ω} (hσ : σ ∈ Ine (F := F) A) {c c' : ZMod (l ^ n)} (h : σ x = ζ ^ c.val * x)
    (h' : σ x' = ζ ^ c'.val * x') : c = c' := by sorry
