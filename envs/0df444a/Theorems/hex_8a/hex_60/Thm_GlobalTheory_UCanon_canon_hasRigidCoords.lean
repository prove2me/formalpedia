-- Prove2me | Theorems.hex_8a.hex_60.Thm_GlobalTheory_UCanon_canon_hasRigidCoords
-- name    : GlobalTheory.UCanon.canon_hasRigidCoords
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T02:34:18.405498+00:00
-- url     : https://prove2.me/theorems/8a60cf9d-424b-515c-a97f-6a892ed27d08
-- title:
--   UCanon: canon has Rigid Coords
-- statement:
--   The UCanon construction uses the canon has Rigid Coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CanonicalFamilyHasPointRigidCoordinates.lean#L12-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CanonicalFamilyHasPointRigidCoordinates.lean#L12-L44

import Mathlib
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_03.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedPointOfValuesInSmallAlgClosedStatement
import Definitions.hex_4c.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonicalFamilyBaseValueMemDescendedPointStatement
import Definitions.hex_e2.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonicalFamilyPeriodsInCoordinatesStatement
import Definitions.hex_59.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonicalFamilyHasPointRigidCoordinates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory

theorem GlobalTheory.UCanon.canon_hasRigidCoords : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H}
    {l : Geo.Tor.Level H} (Xo : Moduli Dw l) (c : Coeff l) (φ : InvFun (𝓞 E)), ∀ (R : Type) [CommRing R] [IsDomain R]
    [IsLocalRing R], GlobalTheory.Mum.Base R → ∀ (C : MonoFam Xo c φ R) (Cn : Canon C), HasRigidCoords C := by sorry
