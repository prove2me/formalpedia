-- Prove2me | Theorems.hex_7d.hex_34.Thm_GlobalTheory_TwistCompare_even_alg
-- name    : GlobalTheory.TwistCompare.even_alg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:45:04.888914+00:00
-- url     : https://prove2.me/theorems/7d34c805-0d0b-5da7-abb6-b300a53d511b
-- title:
--   Twist Compare: even alg
-- statement:
--   The Twist Compare construction uses the even alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCharacterSymmetricDefectTwiceFieldExt.lean#L82-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCharacterSymmetricDefectTwiceFieldExt.lean#L82-L90

import Mathlib
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_7f.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueTorusCompat
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_df.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CubTrivDeltaAndEvenUnique
import Definitions.hex_32.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsEvenCubicalTrivialisationLiftNilpotent
import Definitions.hex_ee.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCharacterSymmetricDefectTwiceFieldExt
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PreTorusInvariance_even_alg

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
open GlobalTheory GlobalTheory.TwistCompare
open GlobalTheory GlobalTheory.UU GlobalTheory.CubTrivTorus GlobalTheory.CubeLift

theorem GlobalTheory.TwistCompare.even_alg {U : Type} [CommGroup U] {A₁ A Wi Wx W₀ E s s' g : U}
    (e₁ : Wi * W₀⁻¹ * A₁ = E * (s * (Wx * W₀⁻¹ * A))) (e₂ : s * Wx = Wi * s')
    (e₃ : g⁻¹ * A₁ = s' * (g * A)) : E = g * g := by sorry
