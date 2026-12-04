-- Prove2me | Theorems.hex_d4.hex_dc.Thm_GlobalTheory_CompanionTheory_RgExhHecke_BackProof_kill
-- name    : GlobalTheory.CompanionTheory.RgExhHecke.BackProof.kill
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:08:25.456594+00:00
-- url     : https://prove2.me/theorems/d4dc4203-82ed-5706-b9f6-831ff9f4bd6e
-- title:
--   Back Proof: kill
-- statement:
--   The Back Proof construction uses the kill property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/HeckeBackward.lean#L182-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/HeckeBackward.lean#L182-L208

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
variable {W : Type*} [AddCommGroup W] [Module ℂ W]

theorem GlobalTheory.CompanionTheory.RgExhHecke.BackProof.kill (T L : Module.End ℂ W) (P : ℂ[X]) (hP : P ≠ 0) (hT : aeval T P = 0) (hc : Commute T L) (a : ℂ)
    (hL : ∀ f ∈ T.maxGenEigenspace a, L f = 0) (f : W) (hf : f ∈ T.maxGenEigenspace a) (y : W)
    (hy : f = L y) : f = 0 := by sorry
