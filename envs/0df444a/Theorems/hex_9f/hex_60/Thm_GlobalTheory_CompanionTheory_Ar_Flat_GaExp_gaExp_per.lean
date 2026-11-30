-- Prove2me | Theorems.hex_9f.hex_60.Thm_GlobalTheory_CompanionTheory_Ar_Flat_GaExp_gaExp_per
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.GaExp.gaExp_per
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T04:37:28.0986+00:00
-- url     : https://prove2.me/theorems/9f60fe19-ac24-40df-8be8-832d09c0cbca
-- title:
--   Ga Exp: ga Exp per
-- statement:
--   The Ga Exp construction uses the ga Exp per property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/IsHolPtsOfFamExp.lean#L186-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/IsHolPtsOfFamExp.lean#L186-L198

import Mathlib
import Definitions.hex_89.hex_3d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExponentialFamilyPeriods
import Definitions.hex_0a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StdSmoothMvPolynomial
import Definitions.hex_2c.hex_60.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLinearLiftOfAdditiveFamily
import Definitions.hex_33.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsDerivAt0OfIsPullback
import Definitions.hex_a5.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_HolPairA
import Definitions.hex_25.hex_e4.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHolPtsOfFamExp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.GaExp
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieInh
variable {R : Type} [CommRing R]

theorem GlobalTheory.CompanionTheory.Ar.Flat.GaExp.gaExp_per {n : ℕ} {B : Set (Fin n → ℂ)} {ψ : (Fin n → ℂ) → (R →+* ℂ)} (hψ : IsHolPts B ψ)
    (b : Fin n → ℂ) : (gaExp hψ).per b = {0} := by sorry
