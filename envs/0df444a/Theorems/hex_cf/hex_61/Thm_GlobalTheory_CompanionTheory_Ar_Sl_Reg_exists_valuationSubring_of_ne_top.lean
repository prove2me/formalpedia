-- Prove2me | Theorems.hex_cf.hex_61.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Reg_exists_valuationSubring_of_ne_top
-- name    : GlobalTheory.CompanionTheory.Ar.Sl.Reg.exists_valuationSubring_of_ne_top
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:54:33.086502+00:00
-- url     : https://prove2.me/theorems/cf6187a1-709d-5500-a26c-38ac0b88659b
-- title:
--   Reg: exists valuation Subring of ne top
-- statement:
--   The Reg construction uses the exists valuation Subring of ne top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TorsionPointValuationRingLift.lean#L124-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TorsionPointValuationRingLift.lean#L124-L141

import Mathlib
import Definitions.hex_11.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TopLeOfClosedPoint
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIntegralNthRootTestModelPoint
import Definitions.hex_ca.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SemiAbelianTorsionFiniteAndClosedPointFiniteOrde
import Definitions.hex_ec.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_JacobsonClosedPointsToolsInt
import Definitions.hex_e4.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianTorsionFiniteAndMulNSurjective
import Definitions.hex_f6.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionPointValuationRingLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
open GlobalTheory.CompanionTheory.Ar.Sl.Reg
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.Reg

theorem GlobalTheory.CompanionTheory.Ar.Sl.Reg.exists_valuationSubring_of_ne_top (L : Type) [Field L] [NumberField L] (p : Ideal (𝓞 L)) (hp : p ≠ ⊤) :
    ∃ (O : ValuationSubring (AlgebraicClosure L)) (ρ : 𝓞 L →+* O),
      (∀ a : 𝓞 L, ((ρ a : O) : AlgebraicClosure L) = algebraMap L (AlgebraicClosure L) (a : L)) ∧
      ∀ a ∈ p, ρ a ∈ IsLocalRing.maximalIdeal O := by sorry
