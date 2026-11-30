-- Prove2me | Theorems.hex_93.hex_3f.Thm_GlobalTheory_CompanionTheory_Ar_TorusModel_lifts_iff
-- name    : GlobalTheory.CompanionTheory.Ar.TorusModel.lifts_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:42:57.016926+00:00
-- url     : https://prove2.me/theorems/933ffe8d-b816-5111-bffe-929d321427f2
-- title:
--   Torus Model: lifts iff
-- statement:
--   The Torus Model construction uses the lifts iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/IsCocharLieLieModel.lean#L131-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/IsCocharLieLieModel.lean#L131-L146

import Mathlib
import Definitions.hex_8d.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLie
import Definitions.hex_6f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSplitTorusPointsMulEquiv
import Definitions.hex_fa.hex_fc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLieLieModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TorusModel
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {S : Scheme.{0}} {X : Type} [AddCommGroup X]

theorem GlobalTheory.CompanionTheory.Ar.TorusModel.lifts_iff {R R' : Type} [CommRing R] [CommRing R'] (x : Sp R ⟶ S) (c : R →+* R') (δ : X →+ R)
    (δ' : X →+ R') :
    (lieModel x).Lifts c (𝟙 (splitTorus S X).left) δ (tanPt (spMap c ≫ x) δ') ↔ ∀ χ, δ' χ = c (δ χ) := by sorry
