-- Prove2me | Theorems.hex_9b.hex_42.Thm_GlobalTheory_Mum_UnitValuedLeadingSection_gs_jK_toOpen_top
-- name    : GlobalTheory.Mum.UnitValuedLeadingSection.gs_jK_toOpen_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:42:46.264113+00:00
-- url     : https://prove2.me/theorems/9b42155e-dfaf-552e-a192-636d6a2ca9cd
-- title:
--   Unit Valued Leading Section: gs j K to Open top
-- statement:
--   The Unit Valued Leading Section construction uses the gs j K to Open top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GsJKToOpenTop.lean#L17-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GsJKToOpenTop.lean#L17-L29

import Mathlib
import Definitions.hex_47.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValSectionUnit
import Definitions.hex_01.hex_20.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_BetaAtClosedPoint
import Definitions.hex_b5.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GsJKToOpenTop
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open GlobalTheory.Mum GlobalTheory.Mum.E8Ring
open GlobalTheory.Mum.UnitValuedLeadingSection
noncomputable section
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.UnitValuedLeadingSection
open Formalism.L2.Pj GlobalTheory.PsiCoordLocal

theorem GlobalTheory.Mum.UnitValuedLeadingSection.gs_jK_toOpen_top {R : Type} [CommRing R] [IsDomain R] (z : (TK R).left) (r : R) :
    gs (jK R) z ⊤ (DegPre.toOpen (R := R) ⊤ r) = thK R z (algebraMap R (FractionRing R) r) := by sorry
