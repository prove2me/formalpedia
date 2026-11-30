-- Prove2me | Theorems.hex_50.hex_5d.Thm_Scott1980_Neighborhood_opStep
-- name    : Scott1980.Neighborhood.opStep
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:40:34.152788+00:00
-- url     : https://prove2.me/theorems/505d049e-1cae-52f6-8167-72723712b4ef
-- title:
--   Neighborhood: op Step
-- statement:
--   **The per-step computation of Theorem 6.9's operator.** For the operator `Op = (k ∘ · ∘ j) ∘ Φ`
--   on the strict function space, `Op(x)` is the strict map `k ∘ T(toStrictMap x) ∘ j`. This is the
--   content of `homOp_apply_filter` plus the defining property `hΦ` of the Definition 6.8 witness `Φ`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem616.lean#L53-L70
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem616.lean#L53-L70

import Definitions.hex_34.hex_44.Def_Scott1980_Neighborhood_Theorem69
import Definitions.hex_8e.hex_87.Def_Scott1980_Neighborhood_Proposition67
import Definitions.hex_9a.hex_3a.Def_Scott1980_Neighborhood_Lemma615
import Definitions.hex_32.hex_0a.Def_Scott1980_Neighborhood_Exercise408
import Definitions.hex_29.hex_16.Def_Scott1980_Neighborhood_Theorem616
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise510
universe w

theorem Scott1980.Neighborhood.opStep (T : Endofunctor DomainObj.{w}) (D E : DomainObj.{w})
    (j : ApproximableMap D.sys (T.obj D).sys) (k : ApproximableMap (T.obj E).sys E.sys)
    (hj : IsStrict j) (hk : IsStrict k)
    (Φ : ApproximableMap (strictFun D.sys E.sys) (strictFun (T.obj D).sys (T.obj E).sys))
    (hΦ : ∀ f : StrictMap D.sys E.sys,
      (toStrictMap (Φ.toElementMap (toStrictFilter f))).1 = T.map (X := D) (Y := E) f.1)
    (x : (strictFun D.sys E.sys).Element) :
    (toStrictMap (((homOp T D E j k hj hk).comp Φ).toElementMap x)).1
      = k.comp ((T.map (X := D) (Y := E) (toStrictMap x).1).comp j) := by sorry
