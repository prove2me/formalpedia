-- Prove2me | Theorems.hex_a1.hex_68.Thm_GlobalTheory_Published_PoitouTate_Model_exists_unramified
-- name    : GlobalTheory.Published.PoitouTate.Model.exists_unramified
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:31:26.986163+00:00
-- url     : https://prove2.me/theorems/a16865bf-f83f-532d-b3b9-afed78e1b40f
-- title:
--   Model: exists unramified
-- statement:
--   The Model construction uses the exists unramified property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/CardH2GaussianField.lean#L175-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/CardH2GaussianField.lean#L175-L249

import Mathlib
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_0a.hex_f3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CardH2GaussianField_d26bba19cb1ae273
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.PoitouTate GlobalTheory.Published.PoitouTate.Model

theorem GlobalTheory.Published.PoitouTate.Model.exists_unramified {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω] {A : ValuationSubring Ω} {v : HeightOneSpectrum (𝓞 F)}
    (hA : IsPlaceOver A v) {n : ℕ} (hn : 2 ≤ n) :
    ∃ χ : Dec (F := F) A → ZMod n, (∀ g h, χ (g * h) = χ g + χ h) ∧ Continuous χ ∧
      (∀ g : Dec (F := F) A, (g : G F Ω) ∈ Ine (F := F) A → χ g = 0) ∧
      ∀ g : Dec (F := F) A, IsFrob (F := F) A (normV v) (g : G F Ω) → χ g = 1 := by sorry
