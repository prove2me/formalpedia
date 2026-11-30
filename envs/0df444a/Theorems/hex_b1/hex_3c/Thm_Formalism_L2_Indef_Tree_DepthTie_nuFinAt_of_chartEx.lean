-- Prove2me | Theorems.hex_b1.hex_3c.Thm_Formalism_L2_Indef_Tree_DepthTie_nuFinAt_of_chartEx
-- name    : Formalism.L2.Indef.Tree.DepthTie.nuFinAt_of_chartEx
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:35:33.662487+00:00
-- url     : https://prove2.me/theorems/b13c7a5e-0595-5f58-b72c-0d86efa96c95
-- title:
--   Depth Tie: nu Fin At of chart Ex
-- statement:
--   The Depth Tie construction uses the nu Fin At of chart Ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteForms/IndefiniteTree/DepthTieSat.lean#L55-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteForms/IndefiniteTree/DepthTieSat.lean#L55-L57

import Definitions.hex_f0.hex_73.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_DepthTie
import Definitions.hex_28.hex_20.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_SaturationChartsHolds
import Definitions.hex_ea.hex_51.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_DepthTieSat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.L2.Indef.Tree.DepthTie
open NumberField IsDedekindDomain
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.L2.DIV Formalism.BasicNotions Formalism.L2.Indef.Tree.DepthCond
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions

theorem Formalism.L2.Indef.Tree.DepthTie.nuFinAt_of_chartEx {D : D7} (T : Core D) (hp : T.Q.Pins) (Dd : DepData D.host.E) [StarRing (𝓞 D.host.E)]
    (hL : LawsPi T Dd) (hE : ∀ j, InR D j → IntChartEx (T.Q.Xo j) T.Q.c) : NuFinAt T Dd := by sorry
