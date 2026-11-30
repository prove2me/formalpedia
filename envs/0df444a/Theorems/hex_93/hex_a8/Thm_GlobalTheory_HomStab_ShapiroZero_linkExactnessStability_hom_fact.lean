-- Prove2me | Theorems.hex_93.hex_a8.Thm_GlobalTheory_HomStab_ShapiroZero_linkExactnessStability_hom_fact
-- name    : GlobalTheory.HomStab.ShapiroZero.linkExactnessStability_hom_fact
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:30:04.984537+00:00
-- url     : https://prove2.me/theorems/93a83cae-7634-5273-a93f-4c4155681bc7
-- title:
--   Shapiro Zero: link Exactness Stability hom fact
-- statement:
--   The Shapiro Zero construction uses the link Exactness Stability hom fact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/ShapiroIsIsoGroupHomologyZero.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/ShapiroIsIsoGroupHomologyZero.lean#L18-L21

import Mathlib
import Definitions.hex_d9.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PermRepSingle
import Definitions.hex_cd.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_ShapiroIsIsoGroupHomologyZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits GlobalTheory.HomStab
open GlobalTheory GlobalTheory.HomStab GlobalTheory.HomStab.ShapiroZero

theorem GlobalTheory.HomStab.ShapiroZero.linkExactnessStability_hom_fact {k G : Type} [CommRing k] [Group G] (B : Rep k G) (v : B.V) :
    (groupHomology.H0Iso B).hom.hom ((groupHomology.H0π B).hom v) = Representation.Coinvariants.mk B.ρ v := by sorry
