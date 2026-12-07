-- Prove2me | Theorems.hex_80.hex_fa.Thm_GlobalTheory_LTRecip_lubinTate_action
-- name    : GlobalTheory.LTRecip.lubinTate_action
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:08:49.360335+00:00
-- url     : https://prove2.me/theorems/80fa8459-dad6-5d12-896e-da3a93ce93e6
-- title:
--   LTRecip: lubin Tate action
-- statement:
--   The LTRecip construction uses the lubin Tate action property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LubinTateAction.lean#L18-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LubinTateAction.lean#L18-L109

import Mathlib
import Definitions.hex_8e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharZeroAdicCompletion
import Definitions.hex_31.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DecompositionGroupLocalGaloisIso
import Definitions.hex_11.hex_38.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasExponentZeroIff_7c7b69a025385da3
import Definitions.hex_d2.hex_25.Def_GroundTheory_LocalFields_ConductorReciprocity
import Definitions.hex_12.hex_69.Def_GroundTheory_LocalFields_LubinTateReciprocity
import Definitions.hex_07.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTateTorsionGaloisActionStatement
import Definitions.hex_e4.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalArtinFrobeniusActionStatement
import Definitions.hex_23.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeilGroupDenseInDecompositionStatement
import Definitions.hex_4d.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalArtinUnitOfUniformizerStatement
import Definitions.hex_cf.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTateAction
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_f8.hex_f2.Thm_GlobalTheory_WeilDeligne_Weil_le_Dec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocDict GroundTheory.LocalField GroundTheory.LocalField.FormalGroup
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.LTRecip

theorem GlobalTheory.LTRecip.lubinTate_action : ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
    (A : ValuationSubring Ω) (w : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A w)
    (a : Weil h →* (w.adicCompletion E)ˣ), IsLocalArtin h a → ∀ (ι : Ω →ₐ[E] Kbar w), IsLocEmb A w ι →
    ∀ [ValuativeRel (Kbar w)] [TopologicalSpace (Kbar w)] [IsValuativeTopology (Kbar w)]
      [ValuativeExtension (w.adicCompletion E) (Kbar w)] {π : 𝒪[w.adicCompletion E]} (hπ : Irreducible π)
      {f : PowerSeries 𝒪[w.adicCompletion E]} (hf : IsLubinTateSeries π f)
      (c : Dec (F := E) A →* (w.adicCompletion E)ˣ),
      Continuous (fun g => ((c g : (w.adicCompletion E)ˣ) : w.adicCompletion E)) →
      (∀ σ : Weil h, ((c ⟨σ, Weil_le_Dec h σ.2⟩ : (w.adicCompletion E)ˣ) : w.adicCompletion E) =
        (a σ : w.adicCompletion E) * (π : w.adicCompletion E) ^ deg σ) →
      ∀ (g : Dec (F := E) A) (τ : GalLoc w), Lifts ι τ (g : G E Ω) →
      ∀ (u : 𝒪[w.adicCompletion E]), (u : w.adicCompletion E) = (c g : w.adicCompletion E) →
      ∀ (n : ℕ), ∀ x ∈ lubinTateTorsion (Kbar w) (hπ := hπ) hf n, lubinTateGalPointMap (hπ := hπ) hf τ x = u • x := by sorry
