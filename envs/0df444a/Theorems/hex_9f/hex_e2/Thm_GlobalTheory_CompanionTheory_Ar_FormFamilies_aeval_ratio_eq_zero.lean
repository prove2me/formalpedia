-- Prove2me | Theorems.hex_9f.hex_e2.Thm_GlobalTheory_CompanionTheory_Ar_FormFamilies_aeval_ratio_eq_zero
-- name    : GlobalTheory.CompanionTheory.Ar.FormFamilies.aeval_ratio_eq_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T23:46:25.077085+00:00
-- url     : https://prove2.me/theorems/9fe2da39-bd1c-527c-b448-00fa76210732
-- title:
--   Form Families: aeval ratio eq zero
-- statement:
--   The Form Families construction uses the aeval ratio eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CoordRelationsHomogeneous.lean#L68-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CoordRelationsHomogeneous.lean#L68-L82

import Mathlib
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_fb.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SmallPointsCoordRatioBoundStatement
import Definitions.hex_74.hex_2a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MatchStatement
import Definitions.hex_de.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordRelationsHomogeneous
import Theorems.hex_16.hex_ff.Thm_GlobalTheory_CompanionTheory_Ar_TiePoints_aeval_ratio_eq_zero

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
variable {Ω : Type} [Field Ω] {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
  (y : (Σ k, J k) → Ω)

theorem GlobalTheory.CompanionTheory.Ar.FormFamilies.aeval_ratio_eq_zero (c : ∀ k, J k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) {f : MRing J}
    (hf : f ∈ mCoordIdeal y) :
    aeval (fun p : Σ k, J k => y p / y ⟨p.1, c p.1⟩) f = 0 := by sorry
