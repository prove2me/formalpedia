-- Prove2me | Theorems.hex_d6.hex_e2.Thm_GlobalTheory_CompanionTheory_RgTransport_shift_lin
-- name    : GlobalTheory.CompanionTheory.RgTransport.shift_lin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:12:51.372208+00:00
-- url     : https://prove2.me/theorems/d6e29beb-3795-504a-b823-ca6eb69e7fc5
-- title:
--   Rg Transport: shift lin
-- statement:
--   The Rg Transport construction uses the shift lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/HasCharSub.lean#L108-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/HasCharSub.lean#L108-L111

import Definitions.hex_b2.hex_a5.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_InfinitesimalCharacterPaths_TensDecomp
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_6e.hex_ea.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QmRowForm
import Definitions.hex_dc.hex_86.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ConjQdet
import Definitions.hex_f8.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CapelliLowestGelfandConj
import Definitions.hex_33.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFiniteIdem
import Definitions.hex_61.hex_c2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HasCharSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgTransport
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.J Formalism.REAL ReciprocityTheory.ChartRestriction.DS GlobalTheory.SmGL
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.RgTransport.shift_lin {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] (f : V →ₗ[ℂ] V')
    (T : Module.End ℂ V) (T' : Module.End ℂ V') (h : ∀ x, f (T x) = T' (f x)) (c : ℂ) (x : V) :
    f ((T - c • (1 : Module.End ℂ V)) x) = (T' - c • (1 : Module.End ℂ V')) (f x) := by sorry
