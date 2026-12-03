-- Prove2me | Theorems.hex_6b.hex_ff.Thm_GlobalTheory_CompanionTheory_Ar_FormFamilies_exists_clear
-- name    : GlobalTheory.CompanionTheory.Ar.FormFamilies.exists_clear
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T23:46:22.699005+00:00
-- url     : https://prove2.me/theorems/6bff1dac-c92e-5621-935d-ab03f37d5903
-- title:
--   Form Families: exists clear
-- statement:
--   The Form Families construction uses the exists clear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CoordRelationsHomogeneous.lean#L149-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CoordRelationsHomogeneous.lean#L149-L173

import Mathlib
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_fb.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SmallPointsCoordRatioBoundStatement
import Definitions.hex_74.hex_2a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MatchStatement
import Definitions.hex_de.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordRelationsHomogeneous
import Theorems.hex_d5.hex_07.Thm_P2M_GroundTheory_Heights__Heights_Inter_PFHoriz_exists_clear_d073348b32e3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FormFamilies
open MvPolynomial
variable {σ : Type*}

theorem GlobalTheory.CompanionTheory.Ar.FormFamilies.exists_clear {Ω : Type} [Field Ω] [CharZero Ω] (r : σ → Ω) {b : Ω}
    (hb : b ∈ Algebra.adjoin ℚ (Set.range r)) :
    ∃ (N : ℕ) (A : MvPolynomial σ ℤ), N ≠ 0 ∧ (N : Ω) * b = aeval r A := by sorry
