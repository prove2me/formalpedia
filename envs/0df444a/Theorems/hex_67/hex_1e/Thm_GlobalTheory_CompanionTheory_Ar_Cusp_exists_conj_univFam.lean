-- Prove2me | Theorems.hex_67.hex_1e.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_exists_conj_univFam
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.exists_conj_univFam
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T17:28:29.676779+00:00
-- url     : https://prove2.me/theorems/671ead16-0c46-5482-9cb0-ac18098ffea2
-- title:
--   Cusp: exists conj univ Fam
-- statement:
--   The Cusp construction uses the exists conj univ Fam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ConjugateUniversalFamily.lean#L298-L300
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ConjugateUniversalFamily.lean#L298-L300

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_a8.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ConjugateUniversalFamily
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_ed.hex_f2.Thm_GroundTheory_Automorphic_IsCongr_map
import Theorems.hex_0c.hex_1c.Thm_GroundTheory_Automorphic_SqNorm_map
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume
open scoped ENNReal InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp

theorem GlobalTheory.CompanionTheory.Ar.Cusp.exists_conj_univFam : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (Ψ : Type) [Fintype Ψ] (j j' n g : ℕ) (Λ : Type) [AddCommGroup Λ] [Module (𝓞 E) Λ] (F : UnivFam E Ψ j j' n g Λ), ∃ F' : UnivFam E Ψ j j' n g Λ, F'.q = F.q ∧ (∀ τ, F'.σ τ = (starRingEnd ℂ).comp (F.σ τ)) ∧ F'.form = -F.form ∧ ∀ t, (∀ x, (F'.R t).P x = star ((F.R (star t)).P x)) ∧ (F'.R t).Hm = (F.R (star t)).Hm.map (starRingEnd ℂ) ∧ ∀ a x, (F'.R t).B a x = star ((F.R (star t)).B a (star x)) := by sorry
