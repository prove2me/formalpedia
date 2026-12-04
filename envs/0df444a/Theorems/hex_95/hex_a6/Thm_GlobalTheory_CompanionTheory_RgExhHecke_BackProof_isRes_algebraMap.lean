-- Prove2me | Theorems.hex_95.hex_a6.Thm_GlobalTheory_CompanionTheory_RgExhHecke_BackProof_isRes_algebraMap
-- name    : GlobalTheory.CompanionTheory.RgExhHecke.BackProof.isRes_algebraMap
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:03:47.99083+00:00
-- url     : https://prove2.me/theorems/95a649c0-8d8c-5023-99b3-fccbc44d45cc
-- title:
--   Back Proof: is Res algebra Map
-- statement:
--   The Back Proof construction uses the is Res algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/HeckeBackward.lean#L54-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/HeckeBackward.lean#L54-L56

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
variable {M : Type} [AddCommGroup M] [Module ℂ M] {S : Submodule ℂ M}

theorem GlobalTheory.CompanionTheory.RgExhHecke.BackProof.isRes_algebraMap (c : ℂ) :
    IsRes S (algebraMap ℂ (Module.End ℂ M) c) (algebraMap ℂ (Module.End ℂ S) c) := by sorry
