-- Prove2me | Theorems.hex_85.hex_ca.Thm_GlobalTheory_PlaceExtField_cdvrExtSt
-- name    : GlobalTheory.PlaceExtField.cdvrExtSt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:56:22.394278+00:00
-- url     : https://prove2.me/theorems/85ca146b-84d7-5df4-aa8a-3c67b874072a
-- title:
--   Place Ext Field: cdvr Ext St
-- statement:
--   The Place Ext Field construction uses the cdvr Ext St property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/CdvrExtSt.lean#L11-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/CdvrExtSt.lean#L11-L18

import Mathlib
import Definitions.hex_d2.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_FinExtIn
import Definitions.hex_61.hex_93.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsCdvrFiniteExtension
import Definitions.hex_2f.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_CdvrExtSt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PlaceExtField

theorem GlobalTheory.PlaceExtField.cdvrExtSt : PullbackSections.CDVRExtSt := by sorry
