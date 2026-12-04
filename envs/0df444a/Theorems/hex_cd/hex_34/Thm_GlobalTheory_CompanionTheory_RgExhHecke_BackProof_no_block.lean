-- Prove2me | Theorems.hex_cd.hex_34.Thm_GlobalTheory_CompanionTheory_RgExhHecke_BackProof_no_block
-- name    : GlobalTheory.CompanionTheory.RgExhHecke.BackProof.no_block
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:08:21.584542+00:00
-- url     : https://prove2.me/theorems/cd34d2cb-25be-54a9-9bf3-8752f995df67
-- title:
--   Back Proof: no block
-- statement:
--   The Back Proof construction uses the no block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/HeckeBackward.lean#L292-L312
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/HeckeBackward.lean#L292-L312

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

theorem GlobalTheory.CompanionTheory.RgExhHecke.BackProof.no_block (hQ : QdetTens) (hS : ScalChar (step X (χ s)) (χ + Pi.single s 1))
    (hfree : ∀ r, χ r ≠ χ s + 1) (f h : Fin n → X.V) (hf : f ∈ stepSub X (χ s))
    (hh : h ∈ stepSub X (χ s)) (e1 : om X h = (χ s - cn n) • h)
    (e2 : om X f = (χ s - cn n) • f + h) : h = 0 := by sorry
