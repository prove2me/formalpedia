-- Prove2me | Theorems.hex_63.hex_3a.Thm_GlobalTheory_HodgeCoh_HypF_toHyp_zero_bijective
-- name    : GlobalTheory.HodgeCoh.HypF.toHyp_zero_bijective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T17:07:13.908161+00:00
-- url     : https://prove2.me/theorems/633a8212-0bfc-59f5-95b2-4fff448f2f21
-- title:
--   Hyp F: to Hyp zero bijective
-- statement:
--   The Hyp F construction uses the to Hyp zero bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/ConeClZeroBijective.lean#L59-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/ConeClZeroBijective.lean#L59-L68

import Mathlib
import Definitions.hex_0e.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PullTotMemBTot
import Definitions.hex_80.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ConeClZeroBijective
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
open CategoryTheory KaehlerDifferential
open GlobalTheory GlobalTheory.HodgeCoh
open GlobalTheory.CatCoh GlobalTheory.CechDR
universe v u
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C]
variable (F : C ⥤ CommAlgCat.{0} R)

theorem GlobalTheory.HodgeCoh.HypF.toHyp_zero_bijective (n : ℕ) : Function.Bijective (HypF.toHyp F 0 n) := by sorry
