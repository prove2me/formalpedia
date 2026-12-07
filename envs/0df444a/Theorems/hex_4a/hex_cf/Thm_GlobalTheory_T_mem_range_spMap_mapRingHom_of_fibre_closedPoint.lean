-- Prove2me | Theorems.hex_4a.hex_cf.Thm_GlobalTheory_T_mem_range_spMap_mapRingHom_of_fibre_closedPoint
-- name    : GlobalTheory.T.mem_range_spMap_mapRingHom_of_fibre_closedPoint
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:09:02.84902+00:00
-- url     : https://prove2.me/theorems/4acf0d6b-49cb-563c-9075-6569f27bf22f
-- title:
--   T: mem range sp Map map Ring Hom of fibre closed Point
-- statement:
--   The T construction uses the mem range sp Map map Ring Hom of fibre closed Point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibreLineOverSurjectionStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibreLineOverSurjectionStatement.lean#L11-L12

import Mathlib
import Definitions.hex_35.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreLineOverSurjection
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_35.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreLineOverSurjectionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.mem_range_spMap_mapRingHom_of_fibre_closedPoint : ∀ (R K : Type) [CommRing R] [Field K] (χ : R →+* K), Function.Surjective χ → ∀ (x : Sp (Polynomial R)), spMap (algebraMap R (Polynomial R)) x = spMap χ (IsLocalRing.closedPoint K) → x ∈ Set.range (spMap (Polynomial.mapRingHom χ)) := by sorry
