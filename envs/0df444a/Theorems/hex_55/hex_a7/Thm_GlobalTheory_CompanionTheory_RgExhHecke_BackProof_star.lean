-- Prove2me | Theorems.hex_55.hex_a7.Thm_GlobalTheory_CompanionTheory_RgExhHecke_BackProof_star
-- name    : GlobalTheory.CompanionTheory.RgExhHecke.BackProof.star
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T09:07:36.36202+00:00
-- url     : https://prove2.me/theorems/55a70324-2754-5400-b10d-ac255a52e702
-- title:
--   Back Proof: star
-- statement:
--   The Back Proof construction uses the star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/HeckeBackward.lean#L243-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/HeckeBackward.lean#L243-L254

import Mathlib
import Definitions.hex_20.hex_25.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_HeckeAlgebraActions_BackStable
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_9b.hex_0d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_QuantumDeterminantTensorStatement
import Definitions.hex_60.hex_ab.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CayleyHamiltonStatementStatement
import Definitions.hex_39.hex_70.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HeckeNonVanishingStatement
import Definitions.hex_e7.hex_fc.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HeckeBackward
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Polynomial
open Formalism.REAL (GlRel qdet qminor Tm)
open Formalism.QuantumDeterminants (capP)
open CompanionTheory.RgExh CompanionTheory.RgExh.Hk
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgExhHecke GlobalTheory.CompanionTheory.RgExhHecke.BackProof
variable {n : ℕ} {X : GMod n} {χ : Fin n → ℂ} {s : Fin n}

theorem GlobalTheory.CompanionTheory.RgExhHecke.BackProof.star (hQ : QdetTens) (hS : ScalChar (step X (χ s)) (χ + Pi.single s 1)) (Y : ℂ) (f : Fin n → X.V)
    (hf : f ∈ stepSub X (χ s)) (i : Fin n) :
    capP (χ + Pi.single s 1) Y • ((Y + cn n) • f i + om X f i) =
      qdet X.E (Y + cn n) ((Y + cn n + 1) • f i + om X f i) := by sorry
