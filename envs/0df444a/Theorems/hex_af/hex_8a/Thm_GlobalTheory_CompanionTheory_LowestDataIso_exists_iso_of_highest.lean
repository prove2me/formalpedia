-- Prove2me | Theorems.hex_af.hex_8a.Thm_GlobalTheory_CompanionTheory_LowestDataIso_exists_iso_of_highest
-- name    : GlobalTheory.CompanionTheory.LowestDataIso.exists_iso_of_highest
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T16:40:38.812164+00:00
-- url     : https://prove2.me/theorems/af8a2f7c-12e9-506e-a94c-b4d0d00c72c2
-- title:
--   Lowest Data Iso: exists iso of highest
-- statement:
--   The Lowest Data Iso construction uses the exists iso of highest property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ExistsIsoOfHighest.lean#L102-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ExistsIsoOfHighest.lean#L102-L203

import Definitions.hex_9a.hex_b6.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_SimpleDistinctness_ScalarCharacterOfL2Embedding
import Definitions.hex_20.hex_1f.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_LowKTypeMultiplicityOneUnconditional
import Definitions.hex_9e.hex_96.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_LowKMultOnePOf
import Definitions.hex_7b.hex_87.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ExistsIsoOfHighest
import Theorems.hex_57.hex_68.Thm_CompanionTheory_D_LK_cyc_stab
import Theorems.hex_4b.hex_be.Thm_CompanionTheory_D_LK_hMultAlg
import Theorems.hex_31.hex_92.Thm_CompanionTheory_D_LK_mem_cyc
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LowestDataIso
open Formalism.REAL (GlRel IsUnitary KHighest IsWeight)
open PI.UpqRep (lowK)
open CompanionTheory.D.DSIC (KUnit KStab)
open CompanionTheory.D.LK (LocFin IsMin Cyc mem_cyc cyc_stab hMultAlg)
variable {n : ℕ} {V V' : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℂ V']
variable {E : Fin n → Fin n → Module.End ℂ V} {E' : Fin n → Fin n → Module.End ℂ V'}

theorem GlobalTheory.CompanionTheory.LowestDataIso.exists_iso_of_highest {ε : Fin n → Bool} {lam : Fin n → ℝ} (hlam : StrictAnti lam) (hE : GlRel E)
    (hE' : GlRel E') (hU : KUnit ε E) (hU' : KUnit ε E') (hF : LocFin ε E) (hF' : LocFin ε E')
    (hM : IsMin ε E lam) (hM' : IsMin ε E' lam)
    (hS : ∀ S : Submodule ℂ V, (∀ a b, ∀ x ∈ S, E a b x ∈ S) → S = ⊥ ∨ S = ⊤)
    (hS' : ∀ S : Submodule ℂ V', (∀ a b, ∀ x ∈ S, E' a b x ∈ S) → S = ⊥ ∨ S = ⊤)
    {v₁ : V} {v₂ : V'} (h₁ : v₁ ≠ 0) (h₂ : v₂ ≠ 0) (k₁ : KHighest ε E (lowK ε lam) v₁)
    (k₂ : KHighest ε E' (lowK ε lam) v₂) :
    ∃ e : V ≃ₗ[ℂ] V', ∀ a b x, e (E a b x) = E' a b (e x) := by sorry
