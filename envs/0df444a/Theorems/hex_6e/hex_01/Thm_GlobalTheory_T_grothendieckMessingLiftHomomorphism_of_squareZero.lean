-- Prove2me | Theorems.hex_6e.hex_01.Thm_GlobalTheory_T_grothendieckMessingLiftHomomorphism_of_squareZero
-- name    : GlobalTheory.T.grothendieckMessingLiftHomomorphism_of_squareZero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T09:34:20.120986+00:00
-- url     : https://prove2.me/theorems/6e01f2dc-6f87-5a3a-a732-9138b57cf3cb
-- title:
--   T: grothendieck Messing Lift Homomorphism of square Zero
-- statement:
--   The T construction uses the grothendieck Messing Lift Homomorphism of square Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GrothendieckMessingLiftHomomorphismOfSquareZeroStatement.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GrothendieckMessingLiftHomomorphismOfSquareZeroStatement.lean#L13-L14

import Mathlib
import Definitions.hex_a3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrothendieckMessingLiftHomomorphismOfSquareZero
import Mathlib
import Definitions.hex_76.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveCrystalHodgeLiftClasses
import Definitions.hex_ca.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsNoetherianRingDualNumber_cfe0f04a08bf1696
import Definitions.hex_de.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrothendieckMessingLiftHomomorphismOfSquareZeroStatement
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.SqLift GlobalTheory.Published GlobalTheory.Published.GrothendieckMessing
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.grothendieckMessingLiftHomomorphism_of_squareZero : AbelianDeRham → ∀ (R R₀ : Type) [CommRing R] [CommRing R₀] (I : Ideal R) (hI : I ^ 2 = 0) (π : R →+* R₀), Function.Surjective π → RingHom.ker π = I → AbelianSchemeLifts.At hI π → LiftHom (divided₂ hI) π := by sorry
