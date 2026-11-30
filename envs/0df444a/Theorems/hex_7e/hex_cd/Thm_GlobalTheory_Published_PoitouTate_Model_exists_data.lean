-- Prove2me | Theorems.hex_7e.hex_cd.Thm_GlobalTheory_Published_PoitouTate_Model_exists_data
-- name    : GlobalTheory.Published.PoitouTate.Model.exists_data
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:55:56.131034+00:00
-- url     : https://prove2.me/theorems/7ecd3f8a-da22-4ffc-9213-0691600300b4
-- title:
--   Model: exists data
-- statement:
--   The Model construction uses the exists data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/CardH2GaussianField.lean#L19-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/CardH2GaussianField.lean#L19-L33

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

theorem GlobalTheory.Published.PoitouTate.Model.exists_data (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω] (l : ℕ) [hl : Fact l.Prime] (r : ℕ) :
    ∃ ζ : Ω, IsPrimitiveRoot ζ (l ^ r) ∧
    ∃ S : Finset (HeightOneSpectrum (𝓞 F)), ContainsAbove S l ∧
    ∃ Av : S → ValuationSubring Ω, (∀ v, IsPlaceOver (Av v) v.1) ∧
    ∃ μ : GS Ω (S : Set (HeightOneSpectrum (𝓞 F))) →* (ZMod (l ^ r))ˣ,
      μ.comp (toGS Ω _) = cycMod F Ω l r ∧ ContAction (charRep μ) := by sorry
