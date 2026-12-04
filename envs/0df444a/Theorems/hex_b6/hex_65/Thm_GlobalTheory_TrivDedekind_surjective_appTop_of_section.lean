-- Prove2me | Theorems.hex_b6.hex_65.Thm_GlobalTheory_TrivDedekind_surjective_appTop_of_section
-- name    : GlobalTheory.TrivDedekind.surjective_appTop_of_section
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:40:34.918578+00:00
-- url     : https://prove2.me/theorems/b665dea8-5ce7-554f-81d0-32f9943f96bf
-- title:
--   Triv Dedekind: surjective app Top of section
-- statement:
--   The Triv Dedekind construction uses the surjective app Top of section property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/SurjectiveAppTopOfSection.lean#L14-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/SurjectiveAppTopOfSection.lean#L14-L22

import Mathlib
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_1a.hex_84.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsGenOfGenericFibre
import Definitions.hex_65.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SurjectiveAppTopOfSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.TrivDedekind

theorem GlobalTheory.TrivDedekind.surjective_appTop_of_section {K : Type} [Field K] {Y : Scheme.{0}} [IsIntegral Y] (p : Y ⟶ Sp K)
    [UniversallyClosed p] (e : Sp K ⟶ Y) (he : e ≫ p = 𝟙 _) : Function.Surjective p.appTop.hom := by sorry
