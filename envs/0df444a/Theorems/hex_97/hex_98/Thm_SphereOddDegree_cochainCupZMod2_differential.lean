-- Prove2me | Theorems.hex_97.hex_98.Thm_SphereOddDegree_cochainCupZMod2_differential
-- name    : SphereOddDegree.cochainCupZMod2_differential
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:36:59.797242+00:00
-- url     : https://prove2.me/theorems/97987fee-a0ad-5f4c-b5ab-65ddc006c34a
-- title:
--   Sphere Odd Degree: cochain Cup ZMod2 differential
-- statement:
--   **Cochain cup Leibniz identity over `ZMod 2`** (restatement of
--   `aw_cochain_leibniz_zmod2`). The cochain coboundary is a derivation for the cup
--   product:
--
--   ```text
--   δ(φ ⌣ ψ) = δφ ⌣ ψ + φ ⌣ δψ.
--   ```
--
--   The two right-hand terms, of degrees `(p+1)+q` and `p+(q+1)`, are transported to
--   the common degree `(p+q)+1` via the cochain degree cast.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CochainCupLeibniz.lean#L83-L90
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CochainCupLeibniz.lean#L83-L90

import Definitions.hex_12.hex_84.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyChainMap
import Definitions.hex_49.hex_1e.Def_NRR_OddSphereDegree_AlgebraicTopology_CochainCupLeibniz
import Theorems.hex_b4.hex_87.Thm_SphereOddDegree_AlexanderWhitney_aw_degree_left_succ
import Theorems.hex_ce.hex_06.Thm_SphereOddDegree_AlexanderWhitney_aw_degree_right_succ

set_option autoImplicit true
open CategoryTheory
open SphereOddDegree.AlexanderWhitney
open SphereOddDegree

theorem SphereOddDegree.cochainCupZMod2_differential {X : TopCat.{0}} (p q : ℕ)
    (φ : singularCochainGroup (ZMod 2) X p) (ψ : singularCochainGroup (ZMod 2) X q) :
    cochainCoboundary (ZMod 2) X (p + q) (cochainCup p q φ ψ)
      = cochainCast (aw_degree_left_succ p q)
          (cochainCup (p + 1) q (cochainCoboundary (ZMod 2) X p φ) ψ)
        + cochainCast (aw_degree_right_succ p q)
            (cochainCup p (q + 1) φ (cochainCoboundary (ZMod 2) X q ψ)) := by sorry
