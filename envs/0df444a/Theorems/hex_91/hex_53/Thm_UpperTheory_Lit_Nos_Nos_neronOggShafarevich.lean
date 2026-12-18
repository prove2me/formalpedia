-- Prove2me | Theorems.hex_91.hex_53.Thm_UpperTheory_Lit_Nos_Nos_neronOggShafarevich
-- name    : UpperTheory.Lit.Nos.Nos.neronOggShafarevich
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:45:04.604487+00:00
-- url     : https://prove2.me/theorems/9153b3bc-f16f-5f5b-817e-3faf933c7b97
-- title:
--   Nos: neron Ogg Shafarevich
-- statement:
--   The Nos construction uses the neron Ogg Shafarevich property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/GoodReduction/NeronOggShafarevich.lean#L22-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/GoodReduction/NeronOggShafarevich.lean#L22-L31

import Mathlib
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_65.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionUnramifiedOfHasGoodReductionStatement
import Definitions.hex_ca.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionUnramifiedImpTateModuleAndInfiniteStatement
import Definitions.hex_d4.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfiniteTorsionUnramifiedOfTateModuleUnramifiedStatement
import Definitions.hex_1f.hex_d8.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GoodReduction_HasGoodReductionOfInfiniteTorsionUnramified
import Definitions.hex_84.hex_9d.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GoodReduction_NeronOggShafarevich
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Nos UpperTheory.Lit.Nos.Nos
open GlobalTheory

theorem UpperTheory.Lit.Nos.Nos.neronOggShafarevich : NeronOggShafarevichSt := by sorry
