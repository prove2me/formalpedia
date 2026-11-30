-- Prove2me | Theorems.hex_54.hex_fa.Thm_GlobalTheory_CompanionTheory_Ar_SncBase_Patch_isLocAt_of_point
-- name    : GlobalTheory.CompanionTheory.Ar.SncBase.Patch.isLocAt_of_point
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:00:30.857226+00:00
-- url     : https://prove2.me/theorems/54fa7bd5-154b-55ca-94f6-4d203e54cd11
-- title:
--   Patch: is Loc At of point
-- statement:
--   The Patch construction uses the is Loc At of point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SncPatchAtEachComponent.lean#L162-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SncPatchAtEachComponent.lean#L162-L193

import Mathlib
import Definitions.hex_9b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSncPatchRat
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_34.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncChartOfSmoothCoords
import Definitions.hex_b8.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIsLocalRingIsFractionRingStalk
import Definitions.hex_77.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncPatchAtEachComponent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase GlobalTheory.CompanionTheory.Ar.SncBase.Patch
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]

theorem GlobalTheory.CompanionTheory.Ar.SncBase.Patch.isLocAt_of_point [CharZero Ω] {ξ : Sp Ω ⟶ X} {D : X.Opens} (hD : IsAffineOpen D)
    (hη : genPt ξ ∈ D) (A : Subalgebra ℚ Ω) (φ : Γ(X, D) ≃+* A)
    (hφ : ∀ x, (φ x : Ω) = ev ξ D hη x) (q : Ideal A) (t : Cpt ξ) (ht : t.1 ∈ D)
    (hq : ∀ x, φ x ∈ q ↔ t.1 ∉ X.basicOpen x) : IsLocAt A q (regAt ξ t) := by sorry
