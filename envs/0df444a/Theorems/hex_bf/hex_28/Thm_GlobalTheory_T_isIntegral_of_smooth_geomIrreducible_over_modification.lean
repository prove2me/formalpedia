-- Prove2me | Theorems.hex_bf.hex_28.Thm_GlobalTheory_T_isIntegral_of_smooth_geomIrreducible_over_modification
-- name    : GlobalTheory.T.isIntegral_of_smooth_geomIrreducible_over_modification
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:19:23.931526+00:00
-- url     : https://prove2.me/theorems/bf2888a3-1e4e-5cd2-985d-3cdde63110c0
-- title:
--   T: is Integral of smooth geom Irreducible over modification
-- statement:
--   The T construction uses the is Integral of smooth geom Irreducible over modification property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegralOfSmoothGeomIrreducibleOverModificatioStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegralOfSmoothGeomIrreducibleOverModificatioStatement.lean#L11-L12

import Mathlib
import Definitions.hex_64.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralOfSmoothGeomIrreducibleOverModificatio
import Definitions.hex_c1.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartValEq
import Definitions.hex_c3.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralOfSmoothGeomIrreducibleOverModificatioStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isIntegral_of_smooth_geomIrreducible_over_modification : ∀ (R : Type) [CommRing R] [IsDomain R] (M : Modif R) (G : Over M.S), Smooth G.hom → GeometricallyIrreducible G.hom → Nonempty G.left → IsIntegral G.left := by sorry
