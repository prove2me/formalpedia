-- Prove2me | Theorems.hex_bc.hex_52.Thm_GlobalTheory_CompanionTheory_GL2DualWhittakerPair_FlR_int4
-- name    : GlobalTheory.CompanionTheory.GL2DualWhittakerPair.FlR.int4
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:00:35.750405+00:00
-- url     : https://prove2.me/theorems/bc52ba36-371c-5e07-b01d-b2bda131bd78
-- title:
--   Fl R: int4
-- statement:
--   The Fl R construction uses the int4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RightPartialFourierTwistedIntegral.lean#L16-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RightPartialFourierTwistedIntegral.lean#L16-L24

import Mathlib
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
import Definitions.hex_c9.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PartialFourierInversion
import Definitions.hex_cf.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightPartialFourierTwistedIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.GL2DualWhittakerPair
open scoped ValuativeRel Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2DualWhittakerPair GlobalTheory.CompanionTheory.GL2DualWhittakerPair.FlR
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]

theorem GlobalTheory.CompanionTheory.GL2DualWhittakerPair.FlR.int4 (f : X × X × X × X → ℂ) (hf : Integrable f (μ.prod (μ.prod (μ.prod μ)))) :
    ∫ q, f q ∂(μ.prod (μ.prod (μ.prod μ))) = ∫ x, ∫ y, ∫ z, ∫ w, f (x, y, z, w) ∂μ ∂μ ∂μ ∂μ := by sorry
