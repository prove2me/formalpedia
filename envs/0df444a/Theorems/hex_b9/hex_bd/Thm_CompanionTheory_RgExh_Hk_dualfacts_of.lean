-- Prove2me | Theorems.hex_b9.hex_bd.Thm_CompanionTheory_RgExh_Hk_dualfacts_of
-- name    : CompanionTheory.RgExh.Hk.dualfacts_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:28:23.914488+00:00
-- url     : https://prove2.me/theorems/b9bde400-27ca-509c-a307-7be7c8da0285
-- title:
--   Hk: dualfacts of
-- statement:
--   The Hk construction uses the dualfacts of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/DiscreteSeriesExhaustion/HeckeAlgebraActions/HeckeDuality/HasCharOfEquiv.lean#L68-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/DiscreteSeriesExhaustion/HeckeAlgebraActions/HeckeDuality/HasCharOfEquiv.lean#L68-L94

import Definitions.hex_97.hex_1d.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_HeckeAlgebraActions_HeckeDuality_GlRelTau
import Definitions.hex_80.hex_af.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ImportsExtraMore
import Definitions.hex_91.hex_61.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_HeckeAlgebraActions_HeckeDuality_HasCharOfEquiv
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
open CompanionTheory CompanionTheory.RgExh CompanionTheory.RgExh.Hk
open Formalism.REAL (GlRel qdet)
variable {n : ℕ}

theorem CompanionTheory.RgExh.Hk.dualfacts_of (hT : QdetTau) (hC : CayleyHam) (hS : StepChar) (hN : NonVan) : DualFacts := by sorry
