-- Prove2me | Theorems.hex_60.hex_db.Thm_GlobalTheory_Mum_UnitValuedLeadingSection_exists_topGood
-- name    : GlobalTheory.Mum.UnitValuedLeadingSection.exists_topGood
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:39:40.935151+00:00
-- url     : https://prove2.me/theorems/60dbed3d-d4ef-5e80-b226-17cf0b5f1843
-- title:
--   Unit Valued Leading Section: exists top Good
-- statement:
--   The Unit Valued Leading Section construction uses the exists top Good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValSectionUnit.lean#L62-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValSectionUnit.lean#L62-L87

import Mathlib
import Definitions.hex_a6.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnifAfterFin
import Definitions.hex_9d.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_E8invTranspose
import Definitions.hex_47.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValSectionUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.UnitValuedLeadingSection
variable (R : Type) [CommRing R] [IsDomain R]
variable {R}

theorem GlobalTheory.Mum.UnitValuedLeadingSection.exists_topGood (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] (P : PolAV (Spec (CommRingCat.of R)))
    (z : (TK R).left) : ∃ J, TopGood P z J := by sorry
