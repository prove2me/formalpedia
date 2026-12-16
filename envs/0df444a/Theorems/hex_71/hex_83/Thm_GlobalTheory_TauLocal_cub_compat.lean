-- Prove2me | Theorems.hex_71.hex_83.Thm_GlobalTheory_TauLocal_cub_compat
-- name    : GlobalTheory.TauLocal.cub_compat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:17:40.396978+00:00
-- url     : https://prove2.me/theorems/7183983b-a73c-54a9-a915-fe41255e57dc
-- title:
--   Tau Local: cub compat
-- statement:
--   The Tau Local construction uses the cub compat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTauLattice.lean#L105-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTauLattice.lean#L105-L116

import Mathlib
import Definitions.hex_92.hex_93.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUnifOfIsMumfordOf
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_1f.hex_2e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullUUnitsCompatGeneric
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_28.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTauLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TauLocal
variable {X U : Type} [AddCommGroup X] [CommGroup U]

theorem GlobalTheory.TauLocal.cub_compat (θ : X → X → X → U) (s01 : ∀ x y z, θ x y z = θ y x z) (s12 : ∀ x y z, θ x y z = θ x z y)
    (coc : ∀ x x' x'' y, θ (x + x') x'' y * θ x x' y = θ x (x' + x'') y * θ x' x'' y) (x x' y y' : X) :
    θ (x + x') y y' * θ x x' y' * θ x x' y = θ x x' (y + y') * θ x y y' * θ x' y y' := by sorry
