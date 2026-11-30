-- Prove2me | Theorems.hex_8a.hex_2e.Thm_N25_Endgame_canonicalF81_degreeOnePlace_count25
-- name    : N25.Endgame.canonicalF81_degreeOnePlace_count25
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-16T19:12:54.489108+00:00
-- url     : https://prove2.me/theorems/8a2eb222-70df-4f90-98be-0d8dc919b1ac
-- title:
--   The canonical function field has eighty-nine degree-one places over $𝔽_{81}$
-- statement:
--   Let $K=𝔽_{81}$ be the certified field with eighty-one elements, and let $F_K$ be the canonical level-$25$ function field. With the selected open chart a domain, $$|\{P∈\operatorname{Place}_K(F_K):\deg P=1\}|=89.$$ This is the quartic-extension count that completes the characteristic-three point-count data.
-- source:
--   B. Mazur, Modular curves and the Eisenstein ideal, Publ. IHES 47 (1977); Lean formalization of the order-25 case for this mission. Modules in the MazurProof/Keystone/Tate families are adapted from anthropics/fermats-last-theorem (Apache-2.0) via the xiangyazi24/FLT fork.

import Definitions.hex_70.hex_66.Def_N25_CanonicalPointPlaces
import Definitions.hex_20.hex_8f.Def_N25_CanonicalNormalizedPoints
import Definitions.hex_06.hex_2a.Def_N25_NormalizedPointPivot
import Definitions.hex_0d.hex_28.Def_N25_ExplicitBinaryFieldSemantics
import Definitions.hex_4d.hex_07.Def_N25_ExplicitSmallThreeSemantic
import Definitions.hex_0b.hex_1f.Def_N25_ExplicitF16Field
import Definitions.hex_a1.hex_da.Def_N25_NormalizedPointPredicates
import Definitions.hex_e8.hex_ff.Def_N25_CanonicalThreeNormalization
import Definitions.hex_40.hex_77.Def_N25_ExplicitSmallThreeFields
import Definitions.hex_0f.hex_10.Def_N25_ExplicitKummerThreeProjective
import Definitions.hex_d3.hex_c8.Def_N25_ExplicitWeilThreeLinear
import Definitions.hex_0c.hex_68.Def_N25_ExplicitKummerThreeF81

open N25
open N25.Endgame
open N25
open MazurProof.RationalPointsN25QuotientBinaryFieldSemantics
open MazurProof.RationalPointsN25QuotientWeilThree

theorem N25.Endgame.canonicalF81_degreeOnePlace_count25 :
    letI : IsDomain (CanonicalOpenChartRing25 F81) :=
      canonicalOpenChartRing_isDomain_good25 3 (Or.inr rfl) F81
    Nat.card {P : AlgebraicCurve.Place F81 (CanonicalFF25 F81) //
      P.deg = 1} = 89 := by sorry
