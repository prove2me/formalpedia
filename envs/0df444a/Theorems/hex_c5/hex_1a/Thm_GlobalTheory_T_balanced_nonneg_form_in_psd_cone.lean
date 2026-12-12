-- Prove2me | Theorems.hex_c5.hex_1a.Thm_GlobalTheory_T_balanced_nonneg_form_in_psd_cone
-- name    : GlobalTheory.T.balanced_nonneg_form_in_psd_cone
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T10:17:19.838393+00:00
-- url     : https://prove2.me/theorems/c51a3f26-809a-58ce-8265-9dba4dcbedc7
-- title:
--   T: balanced nonneg form in psd cone
-- statement:
--   The T construction uses the balanced nonneg form in psd cone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/BalancedNonnegFormInPsdConeStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/BalancedNonnegFormInPsdConeStatement.lean#L8-L9

import Mathlib
import Definitions.hex_e2.hex_b7.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_BalancedNonnegFormInPsdCone
import Definitions.hex_87.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntBilinFormToRealMemBalancedPsdCone
import Definitions.hex_b5.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotIsPrimZero
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_9a.hex_ad.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_BalancedNonnegFormInPsdConeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.CompanionTheory.Ar.Fan
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.balanced_nonneg_form_in_psd_cone : ∀ (O : Type) [CommRing O] [IsDedekindDomain O] [CharZero O] [Module.Finite ℤ O] (bar : O → O), CMOrd O bar → ∀ (X : Type) [AddCommGroup X] [Module O X] [Module.Finite O X] [Module.Projective O X] (β : LinearMap.BilinForm ℤ X), β ∈ balForms bar X → (∀ y, 0 ≤ β y y) → toReal β ∈ psdCone bar X := by sorry
