-- Prove2me | Theorems.hex_a7.hex_56.Thm_GlobalTheory_HeckeGal_Model_frob_abs
-- name    : GlobalTheory.HeckeGal.Model.frob_abs
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:59:20.043347+00:00
-- url     : https://prove2.me/theorems/a756ae20-69e0-5828-8738-2fe33514ef15
-- title:
--   Model: frob abs
-- statement:
--   The Model construction uses the frob abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/AbsPowOneNotIsAlgRat.lean#L58-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/AbsPowOneNotIsAlgRat.lean#L58-L65

import Mathlib
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_41.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AbsCharNotUnitary
import Definitions.hex_de.hex_03.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__AbsPowOneNotIsAlgRat_164ae9f77981016f
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host
open GlobalTheory GlobalTheory.HeckeGal GlobalTheory.HeckeGal.Model
variable (E : Type) [Field E] [NumberField E]

theorem GlobalTheory.HeckeGal.Model.frob_abs {Ω : Type} [Field Ω] [Algebra E Ω] {l : ℕ} [Fact l.Prime] {art : Ideles E →* Gab E Ω}
    (ha : IsGlobalArtin art) {ι : Qbar l ≃+* ℂ} {m : ℕ} {n : (E →+* ℂ) → ℤ} {r : G E Ω →* (Qbar l)ˣ}
    (h : IsLAdicOf art ι (absPow E m) n r) {v : HeightOneSpectrum (𝓞 E)} (hv : ((l : ℕ) : 𝓞 E) ∉ v.asIdeal)
    {A : ValuationSubring Ω} (hA : IsPlaceOver A v) {σ : G E Ω} (hσ : IsFrob (F := E) A (normV v) σ) :
    ((r σ : (Qbar l)ˣ) : Qbar l) = (normV v : Qbar l) ^ m := by sorry
