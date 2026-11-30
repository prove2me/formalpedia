-- Prove2me | Theorems.hex_6b.hex_ba.Thm_MazurProof_RationalPointsN25QuotientSmallThreeSemantic_f27_canonical_normalized_three_card
-- name    : MazurProof.RationalPointsN25QuotientSmallThreeSemantic.f27_canonical_normalized_three_card
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-16T18:19:01.076568+00:00
-- url     : https://prove2.me/theorems/6bba555e-e5b7-4b3b-a4fa-ab01c96dc155
-- title:
--   The characteristic-three canonical curve has twenty points over $𝔽_{27}$
-- statement:
--   Let $F_{27}$ be the certified field with twenty-seven elements and let $C$ be the canonical characteristic-three model. Then $$|C(F_{27})|=20.$$ This is the third extension-field moment in the characteristic-three zeta computation.
-- source:
--   B. Mazur, Modular curves and the Eisenstein ideal, Publ. IHES 47 (1977); Lean formalization of the order-25 case for this mission. Modules in the MazurProof/Keystone/Tate families are adapted from anthropics/fermats-last-theorem (Apache-2.0) via the xiangyazi24/FLT fork.

import Definitions.hex_e8.hex_ff.Def_N25_CanonicalThreeNormalization
import Definitions.hex_20.hex_8f.Def_N25_CanonicalNormalizedPoints
import Definitions.hex_06.hex_2a.Def_N25_NormalizedPointPivot
import Definitions.hex_40.hex_77.Def_N25_ExplicitSmallThreeFields
import Definitions.hex_0f.hex_10.Def_N25_ExplicitKummerThreeProjective
import Definitions.hex_d3.hex_c8.Def_N25_ExplicitWeilThreeLinear
import Definitions.hex_4d.hex_07.Def_N25_ExplicitSmallThreeSemantic

open MazurProof
open MazurProof.RationalPointsN25QuotientSmallThreeSemantic
open MazurProof.RationalPointsN25QuotientWeil
open MazurProof.RationalPointsN25QuotientF2
open MazurProof.RationalPointsN25QuotientWeilThree
open MazurProof.RationalPointsN25QuotientWeilThreeLinear
open MazurProof.RationalPointsN25QuotientKummerThree
open MazurProof.RationalPointsN25QuotientKummerThreeProjective
universe u

theorem MazurProof.RationalPointsN25QuotientSmallThreeSemantic.f27_canonical_normalized_three_card :
    Nat.card {P : NormalizedProjective4 F27 // IsCanonicalNormalizedThree P} = 20 := by sorry
