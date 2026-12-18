-- Prove2me | Theorems.hex_8d.hex_b2.Thm_GlobalTheory_CxForm_HolAtlas_isForm_zFld
-- name    : GlobalTheory.CxForm.HolAtlas.isForm_zFld
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T23:12:02.988755+00:00
-- url     : https://prove2.me/theorems/8db2c1ca-0629-57e4-a34e-de2cc236f270
-- title:
--   Hol Atlas: is Form z Fld
-- statement:
--   The Hol Atlas construction uses the is Form z Fld property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/ExactFormsLeClosedForms.lean#L282-L292
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/ExactFormsLeClosedForms.lean#L282-L292

import Mathlib
import Definitions.hex_eb.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DifferentiableAtDirD
import Definitions.hex_9a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConjFsBasisOfUnitary
import Definitions.hex_75.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExactFormsLeClosedForms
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
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff
open GlobalTheory GlobalTheory.CxForm GlobalTheory.CxForm.HolAtlas
open GlobalTheory.GoodMetric (coordVec)

theorem GlobalTheory.CxForm.HolAtlas.isForm_zFld : (std 1).IsForm zFld := by sorry
