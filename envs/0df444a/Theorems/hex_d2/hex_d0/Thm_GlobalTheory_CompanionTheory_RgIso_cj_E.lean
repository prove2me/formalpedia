-- Prove2me | Theorems.hex_d2.hex_d0.Thm_GlobalTheory_CompanionTheory_RgIso_cj_E
-- name    : GlobalTheory.CompanionTheory.RgIso.cj_E
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T16:31:16.346857+00:00
-- url     : https://prove2.me/theorems/d2d0cf2b-2dd9-5503-8cb5-d067043e34fa
-- title:
--   Rg Iso: cj E
-- statement:
--   The Rg Iso construction uses the cj E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/IsWeightOfIntertwine.lean#L51-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/IsWeightOfIntertwine.lean#L51-L54

import Definitions.hex_9a.hex_b6.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_SimpleDistinctness_ScalarCharacterOfL2Embedding
import Definitions.hex_2d.hex_9d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_IsWeightOfIntertwine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgIso
open CompanionTheory.RgExh
open Formalism.REAL (GlRel qdet qminor Tm KHighest IsWeight)
open CompanionTheory.D.LK (LocFin IsMin)
open CompanionTheory.D.DSIC (KStab)
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.RgIso.cj_E {X Y : GMod n} (e : X.V ≃ₗ[ℂ] Y.V) (he : ∀ a b x, e (X.E a b x) = Y.E a b (e x)) (a b : Fin n) :
    cj e (X.E a b) = Y.E a b := by sorry
