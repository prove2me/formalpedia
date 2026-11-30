-- Prove2me | Theorems.hex_da.hex_4f.Thm_GlobalTheory_VerticalUnit_exists_fibre_generic
-- name    : GlobalTheory.VerticalUnit.exists_fibre_generic
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:19:48.462908+00:00
-- url     : https://prove2.me/theorems/da4fe416-c047-54c4-9c36-1b0e4f915243
-- title:
--   Vertical Unit: exists fibre generic
-- statement:
--   The Vertical Unit construction uses the exists fibre generic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConstMulEqUnit.lean#L107-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConstMulEqUnit.lean#L107-L140

import Mathlib
import Definitions.hex_8b.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TransSec
import Definitions.hex_36.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsUniqueLbIsoPullEqOfCoheightLeOne
import Definitions.hex_c2.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingStalkGeneric
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_66.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIsoStalkMapOfFlatOfSurjectiveOnStalks
import Definitions.hex_e5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ForallGeometricallyIntegralOfSmoothOfGeometrical
import Definitions.hex_2f.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstMulEqUnit
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.VerticalUnit

theorem GlobalTheory.VerticalUnit.exists_fibre_generic {R : Type} [CommRing R] [IsDedekindDomain R] {X : Scheme.{0}} [IsIntegral X]
    (q : X ⟶ Sp R) [Smooth q] [GeometricallyIntegral q] (v : Sp R) (hv : v.asIdeal ≠ ⊥) :
    ∃ (ξ : X) (π : R), π ≠ 0 ∧ (∀ x, q x = v → ξ ⤳ x) ∧ IsDiscreteValuationRing (X.presheaf.stalk ξ) ∧
      Irreducible (X.presheaf.germ ⊤ ξ trivial (ReciprocityTheory.ChartRestriction.G.Geo.Tor.constFn q ⊤ π)) := by sorry
